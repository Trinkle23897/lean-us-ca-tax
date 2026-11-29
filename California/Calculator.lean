import California.Examples
import California.Fiduciary
import California.Sales
import California.PropertyProcedure
import California.Excise
import California.Local
import California.Administration
import California.Sourcing

namespace California.API
open Lean

/-- The annual calculations other than personal income tax. These return
    components for a specified taxpayer or transaction, with explicit units. -/
inductive Annual where
  | company (input : Equity.Company)
  | corporation (input : Enterprise.Corporation)
  | sCorporation (input : Enterprise.SCorporation)
  | llc (totalCAIncome : Nat) (liable waiverOfTaxAndFee : Bool)
  | pte (qualified : Bool) (net priorTax firstPayment : Nat)
  | trust (input : Fiduciary.Return541)
  | sale (transaction : Sales.Transaction)
  | property (parcel : Property.RealProperty)
  | excise (date : Date) (base : Excise.Basis)
  | mandate (income grossThreshold : Nat) (months : List Admin.Uncovered)
  | workIncome (amount : Nat) (resident : Bool) (days : Enterprise.Factor)
  deriving ToJson, FromJson

inductive Request where
  | income (taxpayer : Case)
  | state (taxpayer : StateCase)
  | separate (first second : Case)
  | stock (taxpayer : Case) (lot : Equity.Sale)
  | annual (year : Nat) (unresolved : List String) (calculation : Annual)
  deriving ToJson, FromJson

def required (x : Option α) (why : String) : Except String α :=
  match x with | some y => .ok y | none => .error why

def dollars (n : Int) := Json.mkObj [("dollars", toJson n)]

def annual (t : Annual) : Except String Json := do
  match t with
  | .company c => return toJson (Equity.company c)
  | .corporation c => return toJson (Enterprise.corporate c)
  | .sCorporation c =>
    if c.passive.any (fun p => p.passive > p.gross) then throw "Passive income exceeds gross"
    return dollars (Enterprise.sCorporate c)
  | .llc n liable waiver =>
    return dollars (Enterprise.llc n liable waiver)
  | .pte q n prior paid =>
    return dollars (← required (Enterprise.pte2025 q n prior paid) "2025 PTE election unavailable")
  | .trust x => return dollars (← Fiduciary.checked541 x)
  | .sale t => return toJson (← Sales.compute t)
  | .property p => return toJson (Property.bill p)
  | .excise d b =>
    let n ← required (Excise.taxCents d b) "Review date and excise base"
    return Json.mkObj [("cents", toJson n)]
  | .mandate i t m =>
    return dollars (← required (Admin.mandatePenalty i t m) "Expected 12 monthly coverage counts")
  | .workIncome amount resident days =>
    return dollars (← required (Sourcing.wages amount resident days) "Review workdays")

/-- Separately identified statutory liabilities only. Never sums a
    person's return with property, company or consumption taxes. -/
def evaluate : Request → Except String Json
  | .income c => toJson <$> calculate c
  | .state c => toJson <$> calculateState c
  | .stock c s => toJson <$> Equity.sell c s
  | .separate a b => toJson <$> separatePair a b
  | .annual y unresolved t => do checkScope y unresolved; annual t

def parse (j : Json) : Except String Request := do
  let .ok r := fromJson? (α := Request) j | throw "Invalid request. See the sample inputs."
  if toJson r != j then throw "Unrecognized or missing field. Supply the complete sample schema."
  return r

def la (d : Date) : Sales.Transaction :=
  ⟨d, .verifiedCity "Los Angeles" "Los Angeles", .retailSale, 100000, .ordinary, 0⟩

def parcel : Property.RealProperty := ⟨.continuing 500000 0, 540000, .homeowner, 0, 0⟩

def splitWorker : Case :=
  {Examples.owner with
    household := {Examples.worker with filing := .mfs},
    federalItemize := some false, californiaItemize := some false}

def samples : List (String × Request) :=
  let a := Request.annual 2025 []
  [("worker", .income Examples.owner),
   ("joint", .income Examples.exampleCase),
   ("nonresident", .income Examples.nonresidentCase),
   ("family", .income Examples.youngFamily),
   ("separate", .separate splitWorker splitWorker),
   ("iso", .state Examples.isoState),
   ("qsbs", .stock Examples.owner Examples.stock),
   ("company", a (.company Examples.firm)),
   ("corporation", a (.corporation Examples.firm.california)),
   ("sCorporation", a (.sCorporation {
     financial := false, status := .franchise, incomeBeforeSpecialDeduction := 100000 })),
   ("llc", a (.llc 250000 true false)),
   ("pte", a (.pte true 100000 8000 4000)),
   ("trust", a (.trust {
     kind := .trust, finalDistribution := false, taxable := 60000,
     esbtSIncome := 0, schedulePIncome := 60000 })),
   ("sale", a (.sale (la ⟨2025,4,1⟩))),
   ("property", a (.property parcel)),
   ("workIncome", a (.workIncome 100000 false ⟨700,1000⟩)),
   ("excise", a (.excise ⟨2025,7,1⟩ (.motorFuel .gasoline 100000))),
   ("mandate", a (.mandate 80000 61720 (List.replicate 12 ⟨2,1⟩)))]

set_option maxRecDepth 100000 in
theorem la_switch :
    (Sales.compute (la ⟨2025,3,31⟩)).toOption.map Sales.Receipt.netCents = some 9500 ∧
    (Sales.compute (la ⟨2025,4,1⟩)).toOption.map Sales.Receipt.netCents = some 9750 :=
  by decide +kernel

theorem homeowner_bill : (Property.bill parcel).totalCents = 503000 := by decide +kernel

end California.API
