import TaxLaw.CheckCorporateDeathCredit

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace DeathCredit

structure Values where
  federalGrossCaliforniaCents : Nat
  federalGrossEntireCents : Nat
  otherStateDCOrTerritoryInGrossEstate : Bool
  decedentLeftPropertyHereAndInAnotherState : Bool
  deriving Repr, ToJson, FromJson

/-- Computed using the available credit even if it was not claimed.
    Figures for both federal scenarios are from the same estate. -/
structure Comparison where
  federalWithoutCaliforniaTaxCents : Nat
  federalAfterAvailableCaliforniaCreditCents : Nat
  otherFederalCreditsWithoutStateTax1138_14Cents : Nat
  deriving Repr, ToJson, FromJson

structure Facts where
  decedent : Estate
  finalValue : Option Values
  federalComparison : Option Comparison
  deriving Repr, ToJson, FromJson

structure Money where
  numeratorCents : Nat
  denominator : Nat
  deriving Repr, ToJson, DecidableEq

def shareOfCredit (g : Values) (n : Nat) : Money :=
  if g.federalGrossCaliforniaCents == 0 then ⟨0,1⟩
  else if g.otherStateDCOrTerritoryInGrossEstate || g.decedentLeftPropertyHereAndInAnotherState then
    ⟨n*g.federalGrossCaliforniaCents,1000*g.federalGrossEntireCents⟩
  else ⟨n,1000⟩

def Share (g : Values) (n : Nat) (v : Money) :=
  (g.federalGrossCaliforniaCents = 0 ∧ v.numeratorCents = 0 ∧ v.denominator = 1) ∨
  (0 < g.federalGrossCaliforniaCents ∧
    if g.decedentLeftPropertyHereAndInAnotherState ∨ g.otherStateDCOrTerritoryInGrossEstate then
      v.numeratorCents = g.federalGrossCaliforniaCents*n ∧ v.denominator = g.federalGrossEntireCents*1000
    else v.numeratorCents = n ∧ v.denominator = 1000)

theorem final_gross_ratio (g : Values) (n : Nat) (v : Money) :
    shareOfCredit g n = v ↔ Share g n v := by
  cases v
  simp [Share,shareOfCredit,Nat.mul_comm]
  grind

def allowed (s : Money) (c : Comparison) : Option Money :=
  let without := s.denominator*c.federalWithoutCaliforniaTaxCents
  let withCredit := s.denominator*c.federalAfterAvailableCaliforniaCreditCents
  let floor := s.numeratorCents - s.denominator*c.otherFederalCreditsWithoutStateTax1138_14Cents
  if floor + withCredit > without then none else
    some ⟨min s.numeratorCents (without - withCredit),s.denominator⟩

def CombinedLimit (s : Money) (c : Comparison) (v : Money) :=
  let liability := v.numeratorCents + s.denominator*c.federalAfterAvailableCaliforniaCreditCents
  let noPickup := s.denominator*c.federalWithoutCaliforniaTaxCents
  v.denominator = s.denominator ∧ liability ≤ noPickup ∧ v.numeratorCents ≤ s.numeratorCents ∧
    s.numeratorCents ≤ v.numeratorCents + s.denominator*c.otherFederalCreditsWithoutStateTax1138_14Cents ∧
    (liability = noPickup ∨ v.numeratorCents = s.numeratorCents)

theorem greatest_without_excess (s : Money) (c : Comparison) (v : Money) :
    allowed s c = some v ↔ CombinedLimit s c v := by
  cases v
  simp [allowed,CombinedLimit]
  omega

inductive Provision where
  | pickup | leavesMultistateProperty | includesMultistateProperty
  deriving DecidableEq

inductive Result where
  | preInitiativeLaw
  | noStateDeathCreditOrPickup
  | notMultistateUnderThisText
  | attributedCredit (share : Money)
  | estateTaxPayable (amount : Money)
  deriving Repr, ToJson, DecidableEq

def multistate (p : Provision) (g : Values) :=
  if p == .leavesMultistateProperty then g.decedentLeftPropertyHereAndInAnotherState
  else g.federalGrossCaliforniaCents > 0 && g.otherStateDCOrTerritoryInGrossEstate

def allocate (p : Provision) (x : Facts) (n : Nat) (g : Values) : Option Result :=
  if g.federalGrossCaliforniaCents > g.federalGrossEntireCents then none else
  let s := shareOfCredit g n
  if p != .pickup then
    some (if multistate p g then .attributedCredit s else .notMultistateUnderThisText)
  else if s.numeratorCents == 0 then some (.estateTaxPayable s)
  else (x.federalComparison.bind (allowed s)).map .estateTaxPayable

def Allocation (p : Provision) (x : Facts) (n : Nat) (g : Values) (v : Result) :=
   g.federalGrossCaliforniaCents ≤ g.federalGrossEntireCents ∧
   ∃ s, Share g n s ∧
     ((p ≠ .pickup ∧ ((¬multistate p g ∧ v = .notMultistateUnderThisText) ∨
        (multistate p g ∧ v = .attributedCredit s))) ∨
      (p = .pickup ∧ ((s.numeratorCents = 0 ∧ v = .estateTaxPayable s) ∨
       (s.numeratorCents > 0 ∧ ∃ a c, x.federalComparison = some c ∧
            CombinedLimit s c a ∧ v = .estateTaxPayable a))))

theorem allocation_and_cap (p : Provision) (x : Facts) (n : Nat) (g : Values) (v : Result) :
    allocate p x n g = some v ↔ Allocation p x n g v := by
  simp only [Allocation,←final_gross_ratio,←greatest_without_excess,allocate]
  cases x.federalComparison with
  | none => simp; grind
  | some c =>
    cases h : allowed (shareOfCredit g n) c <;> simp [h] <;> grind

def payable (p : Provision) (x : Facts) : Option Result := do
  match ← maximum x.decedent with
  | .preInitiativeLaw => some .preInitiativeLaw
  | .noStateDeathCreditSince2005 => some .noStateDeathCreditOrPickup
  | .maximumThousandthsOfCent n => x.finalValue.bind (allocate p x n)

def InForce (p : Provision) (x : Facts) (v : Result) :=
  (CreditAtDeath x.decedent .preInitiativeLaw ∧ v = .preInitiativeLaw) ∨
  (CreditAtDeath x.decedent .noStateDeathCreditSince2005 ∧ v = .noStateDeathCreditOrPickup) ∨
  (∃ n g, CreditAtDeath x.decedent (.maximumThousandthsOfCent n) ∧ x.finalValue = some g ∧ Allocation p x n g v)

theorem death_then_allocation (p : Provision) (x : Facts) (v : Result) :
    payable p x = some v ↔ InForce p x v := by
  simp only [InForce,←preserved_estates,←allocation_and_cap,payable]
  cases maximum x.decedent with
  | none => simp
  | some q => cases q <;> cases x.finalValue <;> simp [eq_comm]

def factExample : Facts := ⟨oldEstate,some ⟨105000000,210000000,true,true⟩,
   some ⟨24200000,23000000,200000⟩⟩

def applyProvision (p : Provision) :=
  established "核实死亡日、历史联邦限额、最终总估值及相容的联邦两种税负和其他抵免"
    (death_then_allocation p) factExample

def pickup := applyProvision .pickup
def leftProperty := applyProvision .leavesMultistateProperty
def grossProperty := applyProvision .includesMultistateProperty

theorem cap_reduces_tax_and_new_deaths_need_no_basis :
    payable .includesMultistateProperty factExample =
      some (.attributedCredit ⟨1335000 * 210000000000,210000000000⟩) ∧
    payable .pickup factExample = some (.estateTaxPayable ⟨1200000 * 210000000000,210000000000⟩) ∧
    payable .pickup {factExample with federalComparison := some ⟨24200000,23000000,0⟩} = none ∧
    payable .pickup ⟨⟨⟨2025,1,1⟩,none⟩,none,none⟩ = some .noStateDeathCreditOrPickup := by decide +kernel

end DeathCredit
end TaxLaw.CheckCorporate
