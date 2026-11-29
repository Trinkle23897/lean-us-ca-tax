import TaxLaw.CorporateUS

namespace TaxLaw.Loss
open Lean

/-- Noncorporate §461(l), calendar 2025. Basis, at-risk, §469, and other
    limitations come first. Include the owner's distributive share, not the
    whole partnership. Income and expenses here EXCLUDE those of employees,
    capital items, §§172,199A. Wages belong in §172 but not in §461(l). -/
structure Trade where
  noncapitalIncome : Nat
  eligibleDeductions : Nat
  businessGainsNet : Int
  allGainsNet : Int
  deriving Repr, ToJson, FromJson

def admittedGains (b : Trade) := min b.businessGainsNet.toNat b.allGainsNet.toNat
def result (b : Trade) := (b.noncapitalIncome:Int) - b.eligibleDeductions + admittedGains b

def threshold (joint : Bool) := if joint then 626000 else 313000
def excess (net : Int) (joint : Bool) := (-net - threshold joint).toNat

structure BusinessUse where
  currentNotAllowed : Nat
  previousReleased : Nat
  adjustedIncome : Int
  leavesAsExcess : Nat
  leavesAsNOL : Nat
  deriving DecidableEq, Repr, ToJson

/-- FTB 3461 instructions lines 14b and 15 are different cases.
    With no current business loss, release at most business income.
    With a current loss, release up to the unused threshold.
    Line 17 uses the prior income addback, here reconciled to the
    remaining disallowance. Federal previous excess already enters §172. -/
def priorRoom (net : Int) (joint : Bool) :=
  if net < 0 then (net + threshold joint).toNat else net.toNat

def resolve (ca joint : Bool) (net : Int) (priorState : Nat) : BusinessUse :=
  let add := excess net joint
  let use := if ca then min priorState (priorRoom net joint) else 0
  ⟨add,use,net+add-use,if ca then priorState-use+add else 0,if ca then 0 else add⟩

theorem no_fractional_capital (t : Trade) :
    admittedGains t ≤ t.businessGainsNet.toNat ∧ admittedGains t ≤ t.allGainsNet.toNat ∧
    (t.businessGainsNet ≤ 0 ∨ t.allGainsNet ≤ 0 → admittedGains t = 0) := by
  unfold admittedGains; omega

theorem business_routing (joint : Bool) (net : Int) (p : Nat) :
    let us := resolve false joint net p
    let state := resolve true joint net p
    us = resolve false joint net 0 ∧ us.leavesAsExcess = 0 ∧
      us.leavesAsNOL = state.currentNotAllowed ∧ state.leavesAsNOL = 0 ∧
      state.previousReleased + state.leavesAsExcess = p + state.currentNotAllowed := by
  simp [resolve]; omega

theorem business_floor (net : Int) (joint : Bool) (prior : Nat) :
    let r := resolve true joint net prior
    r.adjustedIncome ≥ -(threshold joint:Int) ∧
    (0 ≤ net → r.adjustedIncome ≥ 0) ∧
    (r.currentNotAllowed > 0 → r.previousReleased = 0) := by
  simp only [resolve,priorRoom,excess,↓reduceIte]; split <;> omega

/-- Form 172 Part I or FTB 3805V Part I, with the corresponding
    state's classification and CA specified disaster removed from
    the ordinary loss. Estates add back §642, §§651,661 amounts
    and exemptions before starting. Line 1 excludes §199A, §250.
    Nonbusiness expenses include the individual's standard deduction. -/
structure Origin where
  startBeforeFloor : Int
  nonbusinessCapitalLoss : Nat
  nonbusinessCapitalGainBefore1202 : Nat
  nonbusinessExpenses : Nat
  nonbusinessOrdinary : Nat
  businessCapitalLoss : Nat
  businessCapitalGain : Nat
  scheduleDNetLoss : Nat
  capitalLossOnReturn : Nat
  excluded1202 : Nat
  previousNOLAndDisasterUsed : Nat
  deriving Repr, ToJson, FromJson

structure Formation where
  excessNonbusinessExpenses : Nat
  disallowedCapital : Nat
  oldDeductionsReversed : Nat
  gainExclusionReversed : Nat
  ordinaryNOL : Nat
  deriving DecidableEq, Repr, ToJson

def make (x : Origin) : Formation :=
  let free := x.nonbusinessOrdinary + (x.nonbusinessCapitalGainBefore1202-x.nonbusinessCapitalLoss)
  let nonbus := x.nonbusinessExpenses-free
  let losses := (x.nonbusinessCapitalLoss-x.nonbusinessCapitalGainBefore1202) +
    (x.businessCapitalLoss - (x.businessCapitalGain + (free-x.nonbusinessExpenses)))
  let netLoss := x.scheduleDNetLoss-x.excluded1202
  let capital := (x.capitalLossOnReturn-netLoss) + (losses-(netLoss-x.capitalLossOnReturn))
  let old := x.previousNOLAndDisasterUsed
  ⟨nonbus,capital,old,x.excluded1202,
    (-x.startBeforeFloor-nonbus-capital-x.excluded1202-old).toNat⟩

theorem no_recycling (x : Origin) (extra : Nat) :
    (make {x with startBeforeFloor := x.startBeforeFloor-extra,
                  previousNOLAndDisasterUsed := x.previousNOLAndDisasterUsed+extra}).ordinaryNOL =
      (make x).ordinaryNOL := by simp only [make]; omega

def simpleOrigin (wages : Nat) (operating : Int) (standard prior : Nat) : Origin :=
  ⟨wages+operating-standard-prior,0,0,standard,0,0,0,0,0,0,prior⟩

theorem only_business (wages standard prior : Nat) (profit : Int) :
    (make (simpleOrigin wages profit standard prior)).ordinaryNOL =
      (-(wages:Int)-profit).toNat := by simp [make,simpleOrigin]; omega

/-- §172(b)(2) uses modified taxable income to measure consumption.
    Deduction and consumption may differ. 'modified' is computed afresh
    before this and later loss years, with the §172(d) modifications. -/
def absorbedUS (year : Nat) (modified : Int) (beforeWithout172199A250 old : Nat) :
    Nat :=
  let cut := beforeWithout172199A250-old
  if year < 2021 then modified.toNat else modified.toNat-(cut-Corp.eighty cut)

def deductibleUS (year : Nat) (nonLife : Bool) (base old recent : Nat) :=
  if nonLife || year < 2021 then old + recent
  else old + min recent (Corp.eighty (base-old))

theorem old_can_exceed (base old recent : Nat) (over : base ≤ old) :
    deductibleUS 2025 false base old recent = old ∧
    absorbedUS 2025 base base old = base := by
  simp [deductibleUS,absorbedUS,Corp.eighty,Nat.sub_eq_zero_of_le over]

def alternative (before regularLimit exempt : Nat) :=
  let a := min regularLimit ((before*9+5)/10)
  a+min exempt (before-a)

theorem alternative_bound (before eligible specific : Nat) :
    alternative before eligible specific ≤ before ∧
    alternative before eligible specific ≤ eligible+specific ∧
    alternative before eligible 0 = min eligible ((before*9+5)/10) := by
  simp only [alternative]; omega

end TaxLaw.Loss
