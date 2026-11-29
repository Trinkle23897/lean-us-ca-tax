import TaxLaw.ResidenceConditions
namespace TaxLaw.Rebuilding
open Lean
open Home DwellingSale Conditional Quoted
set_option maxRecDepth 20000

inductive Instrument where
  | qualifyingDecreeOrIncidentWriting | writtenSeparation | otherDecreeSpousalSupport
  | other
  deriving DecidableEq, Repr, FromJson, ToJson

-- Only credit periods inside the relevant window. These are
-- separate attributions, not permission to add overlapping periods.
inductive SourcePeriod where
  | gift1041
  | grantedToSpouseFormerOrCurrent (p : Instrument) (ownedDuring : Bool)
  | converted (basis1033 : Bool)
  | cooperativeTenant216
  | widowWhileUnmarried
  | rollover1034EffectiveBeforeRepeal
  deriving DecidableEq, Repr, FromJson, ToJson

def creditPeriods (q : SourcePeriod) (holding use : Nat) : Nat × Nat :=
  match q with
  | .gift1041 => tack .section1041Transfer holding use
  | .grantedToSpouseFormerOrCurrent d owned =>
    if owned && d != .other then tack .formerOrCurrentSpouseUseUnderInstrumentWhileOwned holding use
    else (0,0)
  | .converted true => tack .convertedWith1033bBasis holding use
  | .converted false => (0,0)
  | .cooperativeTenant216 => tack .coopStockAndApartment holding use
  | .widowWhileUnmarried => tack .deceasedSpouseWhileNowUnmarried holding use
  | .rollover1034EffectiveBeforeRepeal => (holding,use)

theorem inherit_periods (recognizedBasis : Bool) (h u : Nat) :
    interpret (.implication tacking1033) (some true) (given recognizedBasis) = implied recognizedBasis ∧
    (recognizedBasis → creditPeriods (.converted recognizedBasis) h u = (h,u)) ∧
    creditPeriods .cooperativeTenant216 h u = (h,u) ∧
    creditPeriods .widowWhileUnmarried h u = (h,u) ∧
    creditPeriods .rollover1034EffectiveBeforeRepeal h u = (h,u) := by
  refine ⟨consequences tacking1033 (by decide) _,?_,rfl,rfl,rfl⟩
  intro f; simp [creditPeriods,f,tack]

theorem spouse_periods (h u : Nat) (contract : Instrument) (owns : Bool) :
    creditPeriods .gift1041 h u = (h,0) ∧
    creditPeriods (.grantedToSpouseFormerOrCurrent contract owns) h u =
       if owns && contract != .other then (0,u) else (0,0) := by
  exact ⟨rfl,rfl⟩

-- Overlap between separately attributed ownership periods must
-- be removed. In the joint fallback each credits the union.
def unionTitle (h w duplicate : Nat) := h+w-duplicate

def jointTerms (ca : Bool) (head wife : Occupant) (h w duplicate : Nat) :=
  let years := unionTitle h w duplicate
  (250000*(numerator ca years head+numerator ca years wife)+12)/24

theorem joint_rule (ca : Bool) (a b : Occupant) (h w d : Nat) (ok : d ≤ min h w) :
    let n := unionTitle h w d
    h ≤ n ∧ w ≤ n ∧ jointTerms ca a b h w d ≤ 500000 ∧
    (full ca n a → full ca n b → jointTerms ca a b h w d = 500000) := by
  have m : ∀ p : Occupant, numerator ca (unionTitle h w d) p ≤ 24 := by
    intro p; unfold numerator; split <;> grind
  have := m a; have := m b
  dsimp only
  refine ⟨by unfold unionTitle; omega,by unfold unionTitle; omega,by simp only [jointTerms]; omega,?_⟩
  intro x y; simp [jointTerms,numerator,x,y]

theorem widower_limit (ca : Bool) (s : Home.Sale) (v : Survivor)
    (one : s.spouse = none) (g : s.surviving = some v)
    (fullLimit : full ca s.ownedInWindow s.head) (allowed : disallow s = false) :
    Home.limit ca s = if v.unmarried && v.jointTestsImmediatelyBefore && ISO.within v.death 24 s.sold
      then 500000 else 250000 := by
  simp [Home.limit,survivor,one,g,allowed,numerator,fullLimit]; split <;> rfl

theorem care_use (a : Occupant) :
    (a.usedWhileOwned < 12 → residence a = a.livedMonths) ∧
    (a.incapableOfSelfCare → 12 ≤ a.usedWhileOwned →
       residence a = a.livedMonths+a.licensedCareWhileOwned) := by
  unfold Home.residence; grind

def remainingCap (available alreadyExcluded : Nat) := available-alreadyExcluded

theorem other_interest (ca elected kin previous : Bool) :
    (rule ca (.remainder elected kin previous) =
       .remainderElectionPermittedAndOtherInterestsBarred true ↔
        elected ∧ !kin ∧ !previous) := by simp [rule,and_assoc]

-- §17152(b) does not double the total dollar ceiling.
theorem required_separate_state (federalJoint : Bool) (cap prior claim : Nat) (p : prior ≤ cap) :
    rule true (.stateReturnProhibited18521 federalJoint) =
      .stateJointConditionSatisfiedSubjectToSingleCap federalJoint ∧
    prior+min claim (remainingCap cap prior) ≤ cap := by
  simp [rule,remainingCap]; omega
end TaxLaw.Rebuilding
