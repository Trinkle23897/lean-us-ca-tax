import TaxLaw.CheckCorporateCaliforniaMinimum

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

inductive Sector where
  | corporation | bank | financial
  deriving DecidableEq, Repr, ToJson, FromJson

structure Industry where
  bankUnder23039 : Bool
  otherFinancialBusiness : Bool
  principallyLeasesTangibleMovables : Bool
  sUnder23801 : Bool
  deriving Repr, ToJson, FromJson

def sector (i : Industry) : Sector :=
  if i.bankUnder23039 then .bank
  else if i.otherFinancialBusiness && !i.principallyLeasesTangibleMovables then .financial
  else .corporation

def BusinessSector (i : Industry) : Sector → Prop
  | .bank => i.bankUnder23039
  | .financial => ¬i.bankUnder23039 ∧ i.otherFinancialBusiness ∧ ¬i.principallyLeasesTangibleMovables
  | .corporation => ¬i.bankUnder23039 ∧ (i.principallyLeasesTangibleMovables ∨ ¬i.otherFinancialBusiness)

theorem leasing_exception (i : Industry) (s : Sector) : sector i = s ↔ BusinessSector i s := by
  cases s <;> simp [sector,BusinessSector] <;> grind

def bp (i : Industry) :=
  (if i.sUnder23801 then 150 else 884) + (if sector i == .corporation then 0 else 200)

def Rate2025 (i : Industry) (r : Nat) :=
  (BusinessSector i .corporation ∧
    ((i.sUnder23801 ∧ r = 150) ∨ (¬i.sUnder23801 ∧ r = 884))) ∨
  ((BusinessSector i .bank ∨ BusinessSector i .financial) ∧
    ((i.sUnder23801 ∧ r = 350) ∨ (¬i.sUnder23801 ∧ r = 1084)))

theorem rate_schedule (i : Industry) (r : Nat) : bp i = r ↔ Rate2025 i r := by
  simp only [bp, Rate2025, ← leasing_exception]
  cases sector i <;> cases i.sUnder23801 <;> simp <;> omega

structure Rate where
  percentageInBasisPoints : Nat
  deriving Repr, ToJson, DecidableEq

def rate23186 (i : Industry) := assess (sector i != .corporation) i.sUnder23801 (Rate.mk (bp i))

def Law23186 (i : Industry) :=
  Determination (BusinessSector i .bank ∨ BusinessSector i .financial) i.sUnder23801
    (fun v : Rate => Rate2025 i v.percentageInBasisPoints)

theorem two_points (i : Industry) (y : Outcome Rate) : rate23186 i = y ↔ Law23186 i y := by
  have ok : (sector i != .corporation) ↔ BusinessSector i .bank ∨ BusinessSector i .financial := by
    rw [← leasing_exception, ← leasing_exception]
    cases sector i <;> simp
  exact determines ok Iff.rfl (by rintro ⟨r⟩; simp [rate_schedule]) y

def nonfinancial : Industry := ⟨false,false,false,false⟩
def bank : Industry := ⟨true,false,false,false⟩
def financial : Industry := ⟨false,true,false,false⟩

def bankRate : Rule := rule Law23186 rate23186 two_points financial

/-- Activities remaining after the incidental and de minimis inquiries.
    For customer solicitation the fields describe the customer's orders
    to the taxpayer. §381(c) also covers an independent sales office. -/
inductive Activity where
  | solicitation (tangible : Bool) (approveOutside : Bool) (fillOutside : Bool)
  | forCustomer (tangible : Bool) (approveOutside : Bool) (fillOutside : Bool)
  | independentSalesOfficeOrAgent (onlyTangibleSalesOrOrders : Bool) (principals : Nat) (holdsOut : Bool)
  | additionalBusiness
  deriving Repr, ToJson, FromJson

def sheltered : Activity → Bool
  | .solicitation t a f | .forCustomer t a f => t && a && f
  | .independentSalesOfficeOrAgent t n h => t && n > 1 && h
  | .additionalBusiness => false

def Solicitation : Activity → Prop
  | .solicitation t a f | .forCustomer t a f => t ∧ a ∧ f
  | .independentSalesOfficeOrAgent t n h => 2 ≤ n ∧ h ∧ t
  | .additionalBusiness => False

theorem commerce_protection (a : Activity) : sheltered a ↔ Solicitation a := by
  cases a <;> simp [sheltered, Solicitation, and_assoc]
  grind

/-- Components are separate net taxable amounts attributed to California,
    in cents, before applying 15 USC §381. They can be negative. -/
structure Base where
  interstateTangibleSalesCents : Int
  otherCents : Int
  stateActivitiesByOrOnBehalf : List Activity
  deriving Repr, ToJson, FromJson

def base (incorporatedHere : Bool) (s : Base) : Int :=
  if !incorporatedHere && s.stateActivitiesByOrOnBehalf.all sheltered
  then s.otherCents else s.interstateTangibleSalesCents + s.otherCents

def IncomeMeasure (here : Bool) (s : Base) (b : Int) :=
  let immune := ¬here ∧ ∀ a ∈ s.stateActivitiesByOrOnBehalf, Solicitation a
  (immune ∧ b = s.otherCents) ∨ (¬immune ∧ b - s.interstateTangibleSalesCents = s.otherCents)

theorem income_immunity (h : Bool) (s : Base) (b : Int) :
    base h s = b ↔ IncomeMeasure h s b := by
  simp only [IncomeMeasure, ← commerce_protection]
  unfold base
  split <;> simp_all <;> grind

structure Amounts where
  rateBasisPoints : Nat
  measuredIncomeCents : Int
  annualFloorDollars : Nat
  measuredMillionthsOfDollar : Nat
  chapterTaxBeforeCreditsMillionthsOfDollar : Nat
  deriving Repr, ToJson, DecidableEq

def computeAmounts (i : Industry) (m : MinimumYear) (franchise : Bool) (s : Base) : Amounts :=
  let b := base (domestic m) s
  let tax := b.toNat * bp i
  let minimum := if franchise then floorDollars m else 0
  ⟨bp i,b,minimum,tax,max tax (minimum*1000000)⟩

def AmountsDue (i : Industry) (m : MinimumYear) (franchise : Bool) (s : Base) (a : Amounts) :=
  Rate2025 i a.rateBasisPoints ∧ IncomeMeasure (domestic m) s a.measuredIncomeCents ∧
  (if franchise then FloorDue m a.annualFloorDollars else a.annualFloorDollars = 0) ∧
  a.measuredMillionthsOfDollar = a.rateBasisPoints * a.measuredIncomeCents.toNat ∧
  a.measuredMillionthsOfDollar ≤ a.chapterTaxBeforeCreditsMillionthsOfDollar ∧
  a.annualFloorDollars * 1000000 ≤ a.chapterTaxBeforeCreditsMillionthsOfDollar ∧
  (a.chapterTaxBeforeCreditsMillionthsOfDollar = a.measuredMillionthsOfDollar ∨
   a.chapterTaxBeforeCreditsMillionthsOfDollar = a.annualFloorDollars * 1000000)

theorem greater_charge (i : Industry) (m : MinimumYear) (f : Bool) (s : Base) (a : Amounts) :
    computeAmounts i m f s = a ↔ AmountsDue i m f s a := by
  simp only [AmountsDue, ← rate_schedule, ← income_immunity, ← annual_minimum]
  cases a
  cases f <;> simp [computeAmounts, Nat.mul_comm] <;> grind

theorem s_corporation_bank_and_lease :
    bp {bank with sUnder23801 := true} = 350 ∧
    bp {financial with principallyLeasesTangibleMovables := true} = 884 := by decide +kernel

end TaxLaw.CheckCorporate
