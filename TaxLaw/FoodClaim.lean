import TaxLaw.FoodLedger
namespace TaxLaw.Dine
open Lean
open California SourceReading

structure Counter where
  date : Date
  sale : Sale
  site : Site
  representativeSales : History
  deriving ToJson, FromJson, Repr

def Counter.total (x : Counter) := x.representativeSales.totals x.site
def Counter.tests (x : Counter) := x.total.bind fun z => if z.gross = 0 then none else z.both

def missingEvidence (x : Sale) (both : Option Bool) :=
  (mustDocumentBulk x.parking (suitable x.serving) && !x.parking.salesTicketAndDailyAuditRecords) ||
    (!suitable x.serving && x.toGo && both != some false && !x.recordsOfUnsuitableToGo)

structure Claim where
  exempt6359 : Option Bool
  revoked : Bool
  deriving ToJson, Repr, DecidableEq

def exception (x : Counter) := denial x.sale x.tests == some true
def special (x : Counter) : Claim := ⟨some false,x.sale.election == .electedFailedRecords⟩

def claim (x : Counter) : Claim :=
  let candidate := exemption x.sale x.tests
  ⟨if candidate == some true && missingEvidence x.sale x.tests then none else candidate,
    x.sale.election == .electedFailedRecords⟩

theorem substantiation (x : Counter) :
    (claim x).exempt6359 = some true ↔
      exemption x.sale x.tests = some true ∧ missingEvidence x.sale x.tests = false := by
  unfold claim
  simp; grind

theorem revoked (x : Counter) : (claim x).revoked = true ↔ x.sale.election = .electedFailedRecords := by
  simp [claim]

theorem loss_of_exemption (x : Counter) :
    claim x = if exception x then special x else claim x := by
  by_cases h : denial x.sale x.tests = some true
  · simp [exception,h,special,claim,exception_controls _ _ h]
  · simp only [exception,beq_iff_eq,h,↓reduceIte]

def generalFood : Article "CA:6359" :=
  ⟨checked (fun x : Counter => x.date.valid2025 && actualSize x.sale.serving) exception claim special claim
    (fun x _ => loss_of_exemption x)⟩

-- Homogeneous retail sales to consumers with a tax-exclusive price.
-- Vending must be referred to §6359.2 and the machine calculation.
-- A denied food exemption alone never proves tax is due.
structure Order where
  counter : Counter
  location : Sales.Location
  numberSold : Nat
  priceEachCents : Nat
  otherExemptionEstablished : Option Bool
  deriving ToJson, FromJson, Repr

inductive Assessment where
  | reviewApplicableExemptions | reviewVending | assessed (receipt : Sales.Receipt)
  deriving ToJson, Repr, DecidableEq

def exemptAtSale (c : Claim) (other : Option Bool) :=
  Lists.combine false [c.exempt6359,other]

theorem food_only (c : Claim) (other : Option Bool) :
    exemptAtSale c other = some false ↔ c.exempt6359 = some false ∧ other = some false := by
  unfold exemptAtSale
  cases c.exempt6359 <;> cases other <;> simp [Lists.combine]

def assess (x : Order) (c : Claim) : Except String Assessment := do
  if x.counter.sale.vending then return .reviewVending
  let some freed := exemptAtSale c x.otherExemptionEstablished | return .reviewApplicableExemptions
  let treatment := if freed then Sales.Treatment.otherExemptionEstablished else .ordinary
  let receipt ← Sales.compute ⟨x.counter.date,x.location,.retailSale,
                                x.numberSold*x.priceEachCents,treatment,0⟩
  return .assessed receipt

theorem vending_referred (x : Order) (v : x.counter.sale.vending) (c : Claim) :
    assess x c = .ok .reviewVending := by simp [assess,v]; rfl

structure Summary where
  foodStatus : Option Bool
  excludedCategoryPositions : List Nat
  infantBasis : Option Basis
  oneServing : Bool
  combined : Option Totals
  ratioA : Option Bool
  ratioB : Option Bool
  both : Option Bool
  exceptionsByPosition : Lists.Values
  ruling : Claim
  sale : Assessment
  deriving ToJson, Repr, DecidableEq

def calculate (x : Order) : Except String Summary := do
  let q := x.counter
  let s := q.sale
  if !q.date.valid2025 || x.numberSold == 0 || !actualSize s.serving then
    throw "Supply a valid 2025 date, positive size if measured, and positive unit count"
  let basis := match s.item with | .formula _ => some (basisFor q.date.stamp) | _ => none
  let t := q.total.filter (fun v => v.gross > 0)
  let c := claim q
  let result ← assess x c
  return ⟨foodProduct s.item,exclusionGrounds s.item,basis,suitable s.serving,q.total,t.bind Totals.testA,t.map Totals.testB,
    q.tests,(exclusions s q.tests).slots,c,result⟩
end TaxLaw.Dine
