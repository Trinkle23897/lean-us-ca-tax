import California.Cities
import California.Code

namespace California.Sales
open Lean

/-- Rates are in millionths. The 5,000 public-safety component comes
    from Article XIII §35 of the Constitution. -/
-- RTC 6051 6051.2 6051.3 6051.15 6201 6201.2 6201.3 6201.15 7202 7203
def statewide : Nat := 36875 + 2500 + 5000 + 5000 + 10625 + 12500

inductive Location where
  | verifiedCity (county area : String)
  | verifiedAllIn (ratePPM : Nat)
  deriving FromJson, ToJson, Repr

def City.rate (c : City) (date : Date) : Nat :=
  match date.quarter with | 1 => c.q1 | 2 => c.q2 | 3 => c.q3 | _ => c.q4

/-- Call only once the district obligation and transaction situs have been
    resolved. There is no rate fallback for a missing or ambiguous city. -/
-- RTC 7261 7262
def locationRate (date : Date) (loc : Location) : Option Nat := do
  if !date.valid2025 then none else
  let rate ← match loc with
    | .verifiedAllIn r => some r
    | .verifiedCity county area =>
      (Code.unique? (publishedCities.filter fun c => c.county == county && c.area == area)).map
        (fun c => c.rate date)
  if statewide ≤ rate ∧ rate ≤ 1000000 then some rate else none

/-- Use cents and aggregate the retailer and related persons in each year.
    §6203 uses deliveries into California. §7262 counts sales in or for
    delivery in the state. Use each provision's own base. -/
-- RTC 6203@RTC6203.2019345 7262
def economicNexusCents (previous current : Nat) := decide (previous > 50000000 ∨ current > 50000000)

structure Food where
  eligibleFood : Bool
  servedMeal : Bool
  tableService : Bool
  driveIn : Bool
  nonExceptedAdmission : Bool
  taxableHot : Bool                -- after the separate bakery/beverage exception
  suitableOnPremises : Bool
  grossReceipts : Nat
  foodReceipts : Nat
  retailFoodSales : Nat
  retailInSpecifiedCategories : Nat
  separateAccountingElection : Bool -- fully documented
  deriving ToJson, FromJson, Repr

/-- Non-vending transactions under §6359. Both 80% tests are strict. -/
-- RTC 6359
def foodExempt (f : Food) :=
  let over80 := 5*f.foodReceipts > 4*f.grossReceipts &&
    5*f.retailInSpecifiedCategories > 4*f.retailFoodSales
  f.eligibleFood && !f.servedMeal && !f.tableService && !f.driveIn &&
    !f.nonExceptedAdmission && !f.taxableHot &&
    !(f.suitableOnPremises && over80 && !f.separateAccountingElection)

inductive Treatment where
  | ordinary
  | forResale
  | qualifyingMedicine
  | childrenDiapers
  | specifiedMenstrualProduct
  | food (facts : Food)
  | qualifiedEquipment (priorQualifyingCents : Nat)
  | otherExemptionEstablished
  deriving ToJson, FromJson, Repr

/-- All labels require applicable end use, documentation and statutory
    qualifications. Subsequent taxable use of a resale purchase is separate. -/
-- RTC 6007 6091 6092 6359 6363.9 6363.10 6369
def exempt : Treatment → Bool
  | .ordinary | .qualifiedEquipment _ => false
  | .food f => foodExempt f
  | .forResale | .qualifyingMedicine | .childrenDiapers
  | .specifiedMenstrualProduct | .otherExemptionEstablished => true

-- RTC 6377.1
def partialBase (cents used : Nat) := min cents (20000000000 - used)

theorem partial_cap (p used : Nat) :
    partialBase p used ≤ p ∧ partialBase p used ≤ 20000000000 - used := by
  unfold partialBase; omega

/-- Apply the partial manufacturing exemption to the remaining eligible
    consideration. Round once on the combined gross tax for this transaction. -/
-- RTC 6377.1
def gross (base allowed rate : Nat) :=
  (base*rate - allowed*39375 + 500000) / 1000000

-- RTC 6406@RTC6406.196924
def afterOtherTax (liability paid : Nat) := liability - min liability paid

theorem interstate_cap (liability paid : Nat) :
    afterOtherTax liability paid ≤ liability ∧
    (liability ≤ paid → afterOtherTax liability paid = 0) := by
  unfold afterOtherTax; omega

inductive Kind where
  | retailSale | taxableUse
  deriving FromJson, ToJson, Repr, DecidableEq

structure Transaction where
  date : Date
  location : Location
  kind : Kind
  priceCents : Nat              -- determined under §§6011/6012, exclusive of the tax
  treatment : Treatment
  creditableOtherTaxCents : Nat := 0
  deriving FromJson, ToJson, Repr

structure Receipt where
  ratePPM : Nat
  baseCents : Nat
  partialBaseCents : Nat
  grossCents : Nat
  creditCents : Nat
  netCents : Nat
  deriving ToJson, Repr, DecidableEq

-- RTC 6011 6012 6051 6201 7202 7203 7261 7262
def compute (t : Transaction) : Except String Receipt := do
  let some rate := locationRate t.date t.location | throw "Unresolved taxing jurisdiction or date"
  if t.kind == .retailSale && t.creditableOtherTaxCents > 0 then
    throw "The other-state credit is a use-tax credit"
  if let .food f := t.treatment then
    if f.foodReceipts > f.grossReceipts || f.retailInSpecifiedCategories > f.retailFoodSales then
      throw "Invalid 80/80 test denominators"
  let base := if exempt t.treatment then 0 else t.priceCents
  let eligible := match t.treatment with
    | .qualifiedEquipment used => partialBase base used
    | _ => 0
  let tax := gross base eligible rate
  let net := afterOtherTax tax t.creditableOtherTaxCents
  return ⟨rate, base, eligible, tax, tax-net, net⟩

/-- FTB 540 line 91 election for eligible personal items *each* below
    $1,000. Business and larger purchases require actual tax computations. -/
-- RTC 6452.1 18510
def personalLookup (agi : Int) : Nat :=
  let a := agi.toNat
  if a < 100000 then max 1 (a/10000) else
  if a < 125000 then 11 else if a < 150000 then 14 else
  if a < 175000 then 16 else if a < 200000 then 19 else (a+5000)/10000

-- RTC 6405
def qualifiedHandCarriedBase (valueCents prior30DaysCents : Nat) :=
  valueCents - (80000-prior30DaysCents)

theorem thresholds : economicNexusCents 50000000 0 = false ∧ economicNexusCents 0 50000001 = true ∧
    gross 100000 100000 statewide = 3313 ∧
    gross 100000 (partialBase 100000 19999950000) statewide = 5281 := by decide +kernel

end California.Sales
