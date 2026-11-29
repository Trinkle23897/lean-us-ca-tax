import TaxLaw.ReturnedPolicyPremium
import TaxLaw.LongTermCare
namespace TaxLaw.ProtectedLaw
open Lean
open Conform
-- §101(g). The relevant 24 months are the physician's
-- prognosis measured from certification. There is no
-- test here of how many months the patient actually lived.
deriving instance Repr,ToJson,FromJson for Chronic
structure CareStatus where
 physician1861r1CertifiedExpectedMonthsUntilDeath : Option Nat
 conditions7702Bc2 : Chronic
 deriving Repr,ToJson,FromJson
inductive Level
 | terminal | chronic | neither
 deriving Repr,DecidableEq,ToJson,FromJson
def statusOf (x : CareStatus) : Level :=
 if x.physician1861r1CertifiedExpectedMonthsUntilDeath.any (·≤24) then .terminal
 else if ill x.conditions7702Bc2 then .chronic else .neither
def EndStage (x : CareStatus) : Prop :=
 ∃ m≤24, x.physician1861r1CertifiedExpectedMonthsUntilDeath=some m
def ChronicTest (s : Chronic) : Prop :=
 s.licensedCertificationLast12Months ∧
 (s.equivalentDisability ∨ s.severeCognitionSubstantialSupervision ∨
   (s.inabilityFromFunctionalLossDays≥90 ∧ s.substantialAssistanceNeeded.eraseDups.length≥2))
theorem terminal_first (x : CareStatus) (v : Level) :
 some (statusOf x)=some v ↔ match v with
 | .terminal => EndStage x
 | .chronic => ¬EndStage x ∧ ChronicTest x.conditions7702Bc2
 | .neither => ¬EndStage x ∧ ¬ChronicTest x.conditions7702Bc2 := by
 cases v <;> cases s:x.physician1861r1CertifiedExpectedMonthsUntilDeath <;>
  simp [statusOf,EndStage,s,ChronicTest,ill] <;> grind

structure Viatical where
 regularBusiness : Bool
 stateOfInsuredRequiresLicense : Bool
 stateLicenseForThisClass : Bool
 standards8And9OrAnalogForChronic : Bool
 priceCompliesWithApplicableModelOrNAICStandards : Bool
 deriving Repr,ToJson,FromJson
def purchaserEligible (x : Viatical) :=
 x.regularBusiness && (x.stateLicenseForThisClass || (!x.stateOfInsuredRequiresLicense &&
   x.standards8And9OrAnalogForChronic && x.priceCompliesWithApplicableModelOrNAICStandards))
theorem permitted_provider (p : Viatical) (v : Bool) :
 some (purchaserEligible p)=some v ↔ (v=true ↔ p.regularBusiness ∧
 (p.stateLicenseForThisClass ∨ (¬p.stateOfInsuredRequiresLicense ∧
   p.priceCompliesWithApplicableModelOrNAICStandards ∧ p.standards8And9OrAnalogForChronic))) := by
 simp [purchaserEligible,ExclusionLaw.sameAnswer v];grind

-- One subject matter. Other, non-analogous, standards
-- continue to apply. State of policyholder for this test.
structure OverlappingStandards where
 federalSpecified7702BgOr4980C : Bool
 naicAdoptedChronic : Bool
 stateAdoptedChronic : Bool
 stateSupersedesNAICUnder4980Cf : Bool
 deriving Repr,ToJson,FromJson
def whichRules (x : OverlappingStandards) :=
 (x.federalSpecified7702BgOr4980C && !x.naicAdoptedChronic && !x.stateAdoptedChronic,
  x.naicAdoptedChronic && !(x.stateAdoptedChronic && x.stateSupersedesNAICUnder4980Cf),x.stateAdoptedChronic)
theorem overlapping_subject (p : OverlappingStandards) (v : Bool × Bool × Bool) :
 some (whichRules p)=some v ↔
 (v.1=true ↔ ¬p.stateAdoptedChronic ∧ ¬p.naicAdoptedChronic ∧ p.federalSpecified7702BgOr4980C) ∧
 (v.2.1=true ↔ p.naicAdoptedChronic ∧ (p.stateAdoptedChronic → ¬p.stateSupersedesNAICUnder4980Cf)) ∧
 v.2.2=p.stateAdoptedChronic := by
 rcases v with ⟨a,b,c⟩;simp [whichRules,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
def prognosis (n : Nat) : CareStatus :=
 ⟨some n,⟨true,[.dressing,.bathing,.dressing],95,false,false⟩⟩
end TaxLaw.ProtectedLaw
