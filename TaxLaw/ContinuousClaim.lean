import TaxLaw.StateDependent
import TaxLaw.VeteranTimeliness
import TaxLaw.VeteranClaim
namespace TaxLaw.JointCondition
open Lean
open Procedure Relief ParcelClaims Realty 
inductive Begins where
  | rating (effective : Date)
  | buyer (buy live : Date)
  | inOwnedHome (lives : Date)
  | survivorOfServiceConnectedDeath (died : Date)

def eligibilityDate (qualified : Bool) (q : Begins) : Option Date :=
  if !qualified then none else
  match q with
  | .rating d | .inOwnedHome d | .survivorOfServiceConnectedDeath d => if d.valid then some d else none
  | .buyer d live =>
    if d.valid && live.valid && d.stamp ≤ live.stamp then some (firstPurchase d live) else none
theorem purchase_timing (d live : Date) (h : d.valid ∧ live.valid ∧ d.stamp ≤ live.stamp) :
    (eligibilityDate true (.buyer d live) = some d ∨
       eligibilityDate true (.buyer d live) = some live) ∧
    (live.stamp ≤ (California.Statute.plusDays 90 d).stamp →
       eligibilityDate true (.buyer d live) = some d) := by
  simp [eligibilityDate,h.1,h.2.1,h.2.2,firstPurchase]; grind

-- Eligibility for a new claim and preservation of an existing
-- claim are separate. For §279(b)(2)(A) test actual residence
-- immediately before confinement. Only a third-party letting counts.
def present279 (priorResidence : Bool) : Occupation → Bool
  | .careFacility _ _ _ thirdParty => priorResidence && !thirdParty
  | o => occupied o

structure ExistingClaim where
  record : ClaimantCase
  grantedWhileQualified : Bool
  livedThereImmediatelyBeforeConfinement : Bool
  titleChanged : Bool
  transferredToIneligible : Bool
  alteredToNondwelling : Bool
  ceasedDisabled : Bool
  survivingSpouseRemarried : Bool
  deriving Repr, ToJson, FromJson

def remains (x : ExistingClaim) :=
  present279 x.livedThereImmediatelyBeforeConfinement x.record.occupation
def continuing (x : ExistingClaim) :=
  x.grantedWhileQualified && !x.titleChanged && remains x &&
    !x.alteredToNondwelling && !x.ceasedDisabled && !x.survivingSpouseRemarried

theorem uninterrupted (x : ExistingClaim) :
    continuing x ↔ x.grantedWhileQualified ∧
      preview vetContinuing
        [(6,x.titleChanged),(7,!remains x),(11,x.alteredToNondwelling),
         (12,x.ceasedDisabled),(13,x.survivingSpouseRemarried)] = some .trueOnly := by
  apply_list vetContinuing
  simp [continuing]; grind

theorem exceptions_to_absence (a b c d e : Bool) :
    (present279 a (.damaged b c d) ↔ b ∧ c ∧ d) ∧
    (present279 a (.destroyed b c d e) ↔ b ∧ c ∧ d ∧ e) ∧
    (present279 a (.careFacility b c d e) ↔ a ∧ e = false) := by
  simp [present279,occupied]; grind

-- An exception to continuity alone cannot establish cessation
-- and a §531.1 escape assessment. Require a §276.3 event.
def termination (underExemption : Bool) (transferredIneligible residencyEnded : Option Date) :=
  if !underExemption then none else
  match transferredIneligible,residencyEnded with
  | none,b => b
  | some a,none => some a
  | some a,some b => some (if a.stamp ≤ b.stamp then a else b)
theorem first_assessment (a b : Date) :
    termination true none none = none ∧ termination true (some a) none = some a ∧
    termination true none (some b) = some b ∧
    (termination true (some a) (some b)).map (fun d => d.stamp) = some (min a.stamp b.stamp) := by
  simp [termination]; split <;> omega

def assessorComplies (receives verified periodicAudit monitoring : Bool) :=
  !receives || (verified && periodicAudit && monitoring)
theorem audit_and_control (v p m : Bool) :
    assessorComplies true v p m ↔ v ∧ p ∧ m := by simp [assessorComplies]; grind
end TaxLaw.JointCondition
