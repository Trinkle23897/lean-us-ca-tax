import California.Year

namespace TaxLaw.Retained
open Lean

/-! §§531–547. Domestic standalone C company. The §543 and §544
    amounts, accruals, E&P and the adjustments and distribution deductions
    under §§535,545,561 have to be established independently. Assessing the
    accumulated earnings tax in a disputed case is outside this calculator. -/
structure Finance where
  ordinaryGross : Nat
  active : Nat
  adjustedHolding : Nat
  directDeductions : Nat
  maximumLoansToAnyTenPercentShareholder : Nat
  deriving Repr, FromJson, ToJson

def qualified (f : Finance) : Bool :=
  f.ordinaryGross > 0 && 5*f.active ≥ 3*f.ordinaryGross &&
    5*f.adjustedHolding ≤ f.ordinaryGross &&
    100*f.directDeductions ≥ 15*min 500000 f.active + 5*(f.active-500000) &&
    f.maximumLoansToAnyTenPercentShareholder ≤ 5000

theorem excess_insider_loan (f : Finance) (h : f.maximumLoansToAnyTenPercentShareholder > 5000) :
    qualified f = false := by simp [qualified, Nat.not_le.mpr h]

inductive Category
  | ordinary | exempt | bankOrBuildingLoan | lifeInsurance | surety | foreign | licensedSBIC
  | finance (data : Finance) | title11 (majorAvoidancePurpose : Bool)
  deriving Repr, FromJson, ToJson

def excepted : Category → Bool
  | .ordinary => false
  | .finance amounts => qualified amounts
  | .title11 purpose => !purpose
  | _ => true

structure Facts where
  category : Category
  adjustedOrdinaryGross : Nat
  holdingIncome : Nat
  /-- Highest fraction owned by five or fewer statutory individuals on
      any one date during the last half, AFTER constructive ownership. -/
  maxFiveValue : Nat
  outstandingThen : Nat
  merelyHolding : Bool
  personalService : Bool
  beyondReasonableNeeds : Bool
  preponderanceToContrary : Bool
  /-- Other finding under §532(a). §533(b) alone is prima facie. -/
  establishedAvoidance : Option Bool
  priorAccumulatedEP : Nat
  reasonableRetainedEP : Nat
  capitalGainDeduction535 : Nat
  /-- Signed total of adjustments to pre-NOL income, other than the
      separately stated figures and federal tax accrued in this year.
      The §535 amount EXCLUDES the §535(b)(6) deduction. -/
  other535 : Int
  other545 : Int
  allowablePrecedingLoss545 : Nat
  dividendsPaid535 : Nat
  dividendsPaid545 : Nat
  verifiedIndependentCompanyAdjustmentsAttributionAndAccruals : Bool
  deriving Repr, FromJson, ToJson

def thresholds (f : Facts) : Bool :=
  5*f.holdingIncome ≥ 3*f.adjustedOrdinaryGross && 2*f.maxFiveValue > f.outstandingThen

def holding (f : Facts) := thresholds f && !excepted f.category
def avoidance (f : Facts) : Option Bool :=
  if f.beyondReasonableNeeds && !f.preponderanceToContrary then some true
  else f.establishedAvoidance

theorem purpose_requires_evidence (f : Facts) (h : f.establishedAvoidance = none) :
    avoidance f = some true ↔ f.beyondReasonableNeeds ∧ !f.preponderanceToContrary := by
  simp [avoidance,h]

def credit (f : Facts) : Nat :=
  let floor := (if f.personalService then 150000 else 250000) - f.priorAccumulatedEP
  if f.merelyHolding then 250000 - f.priorAccumulatedEP
  else max floor (f.reasonableRetainedEP - f.capitalGainDeduction535)

theorem holding_floor (f : Facts) (h : f.merelyHolding) :
    credit f = 250000-f.priorAccumulatedEP := by simp [credit,h]

inductive Charge | none | holding | accumulated
  deriving DecidableEq, ToJson, Repr

def classify (isPHC exempt passiveForeign avoids : Bool) : Charge :=
  if exempt || passiveForeign then .none else
  if isPHC then .holding else if avoids then .accumulated else .none

theorem phc_displaces (avoids : Bool) : classify true false false avoids = .holding := by rfl

/-- No §443(b) scaling in either levy. Exact cents on a dollar base.
    Only the final schedule amount is rounded for a whole-dollar return. -/
def percentage := 20
def cents (c : Charge) (base : Nat) := if c = .none then 0 else percentage * base
def rounded (value : Nat) := (value+50)/100

theorem rates (x : Nat) :
    cents .holding x = 20*x ∧ cents .accumulated x = 20*x ∧ cents .none x = 0 := by
  simp [cents,percentage]

def validate (f : Facts) : Except String Unit := do
  if !f.verifiedIndependentCompanyAdjustmentsAttributionAndAccruals ||
      f.adjustedOrdinaryGross = 0 || f.holdingIncome > f.adjustedOrdinaryGross ||
      f.outstandingThen = 0 || f.maxFiveValue > f.outstandingThen then
    throw "Verify §§535,543–545,561, accruals and last-half attributed ownership"
  match f.category with
  | .foreign | .exempt | .lifeInsurance | .surety =>
    throw "Special company regimes outside domestic C corporation projection"
  | .finance a =>
    if a.active > a.ordinaryGross || a.adjustedHolding > a.ordinaryGross then
      throw "Review the §542(d) reclassifications"
  | _ => pure ()
  if !holding f && ((avoidance f).isNone ||
      (avoidance f = some true && f.establishedAvoidance = some false)) then
    throw "Establish §532 purpose. A mere holding company is prima facie evidence only."

structure Result where
  levy : Charge
  earningsCredit : Nat
  chargedBase : Nat
  exactCents : Nat
  tax : Nat
  deriving Repr, ToJson, DecidableEq

def compute (f : Facts) (beforeNol : Int) (accruedFederal : Nat) : Result :=
  let charge := classify (holding f) false false (avoidance f == some true)
  let allowance := if charge = .accumulated then credit f else 0
  let after := beforeNol - accruedFederal
  let base := match charge with
    | .none => 0
    | .holding => (after+f.other545-f.allowablePrecedingLoss545-f.dividendsPaid545).toNat
    | .accumulated => (after+f.other535-f.capitalGainDeduction535-f.dividendsPaid535-allowance).toNat
  let payable := cents charge base
  ⟨charge,allowance,base,payable,rounded payable⟩

theorem one_surcharge (f : Facts) (u : Int) (accrued : Nat) :
    let r := compute f u accrued
    r.exactCents = cents r.levy r.chargedBase ∧
      r.tax = rounded r.exactCents ∧ (holding f → r.earningsCredit = 0) := by
  dsimp only [compute]
  refine ⟨rfl,rfl,?_⟩
  intro h
  simp [classify,h]

end TaxLaw.Retained
