import TaxLaw.YouthAmount
namespace TaxLaw.FilingCredit
open Lean
-- Duties in addition to the numerical form. All the results here
-- are consequences of the named sections, subject to other law.
inductive Instrument where
  | rule | guideline | procedure | otherGuidance
  | regulation (appropriate : Bool)
  deriving Repr, ToJson, FromJson, DecidableEq

structure Rulemaking where
  boardMayIssue : Bool
  exemptFromChapter35 : Bool
  mayAdoptAsDeemedEmergency : Bool
  emergencyExemptFromOAL : Bool
  emergencyInEffectNow : Bool
  deriving Repr, ToJson, DecidableEq

def rulemaking (credit : CreditCA) (kind : Instrument)
    (forThisSection emergencyFiledWithSOS revisedOrRepealed : Bool) : Rulemaking :=
  let proper := forThisSection && match kind with | .regulation a => a | _ => true
  let excluded := proper && match kind with
    | .rule => credit != .foster
    | .guideline | .procedure => true
    | .regulation _ => credit == .foster
    | .otherGuidance => false
  let emergency := proper && kind == .regulation true && credit != .foster
  ⟨proper,excluded,emergency,emergency,emergency && emergencyFiledWithSOS && !revisedOrRepealed⟩

theorem emergency_term (c : CreditCA) (k : Instrument) (p filed ended : Bool) :
    (rulemaking c k p filed ended).emergencyInEffectNow ↔
      c ≠ .foster ∧ k = .regulation true ∧ p ∧ filed ∧ ¬ended := by
  cases k <;> simp [rulemaking] <;> grind

theorem rulemaking_difference (c : CreditCA) (filed ended : Bool) :
    let r := rulemaking c (.regulation true) true filed ended
    r.boardMayIssue ∧ (r.exemptFromChapter35 ↔ c = .foster) ∧
      (r.emergencyExemptFromOAL ↔ c ≠ .foster) := by simp [rulemaking]

-- §17052(q). Distinguish the request for BOTH evidence categories
-- from the taxpayer's independent duty on receiving a valid SSN.
structure ItinDuties where
  vehicleCode128019AndRulesIdentification : Bool
  identificationUsedToReportEarnings : Bool
  notifyFTBOnPrescribedTerms : Bool
  deriving DecidableEq, ToJson, Repr

def itinDuties (eligibleClaimantSpouseOrQCUsingITIN request newSSN : Bool) : ItinDuties :=
  let documents := eligibleClaimantSpouseOrQCUsingITIN && request
  ⟨documents,documents,eligibleClaimantSpouseOrQCUsingITIN && newSSN⟩

theorem two_obligations (used request ssn : Bool) :
    let d := itinDuties used request ssn
    (d.identificationUsedToReportEarnings ∧ d.vehicleCode128019AndRulesIdentification ↔ used ∧ request) ∧
    (d.notifyFTBOnPrescribedTerms ↔ used ∧ ssn) := by simp [itinDuties]

-- Specific 8 USC 1621(d) authorization. It does not waive §32
-- or any independent requirement for identification or residency.
def afterAlienBar (_credit : CreditCA) (otherwiseQualifies _undocumented : Bool) := otherwiseQualifies

theorem status_alone (k : CreditCA) (otherwiseQualifies : Bool) :
    afterAlienBar k otherwiseQualifies true = afterAlienBar k otherwiseQualifies false ∧
     afterAlienBar k false true = false := ⟨rfl,rfl⟩

structure Verification where
  mustSeekNecessaryApprovals : Bool
  dssMustProvideNecessaryDataToFTB : Bool
  exploreLawfulAlternativesWithFTB : Bool
  receivedDataConfidential : Bool
  proposedUsePermittedByThisPurposeTest : Bool
  deriving DecidableEq, ToJson, Repr

def fosterVerification (necessaryApprovalsGranted eligiblePlacement needed108508
    receivedData directlyForFYTC : Bool) : Verification :=
  ⟨!necessaryApprovalsGranted,necessaryApprovalsGranted && eligiblePlacement && needed108508,
    !necessaryApprovalsGranted,receivedData,receivedData && directlyForFYTC⟩

theorem confidentiality (approval qualified needed received purpose : Bool) :
    let v := fosterVerification approval qualified needed received purpose
    (v.dssMustProvideNecessaryDataToFTB ↔ approval ∧ qualified ∧ needed) ∧
    (¬approval → v.mustSeekNecessaryApprovals ∧ v.exploreLawfulAlternativesWithFTB) ∧
    (received → v.receivedDataConfidential) ∧
    (v.proposedUsePermittedByThisPurposeTest → received ∧ purpose) := by
  simp [fosterVerification,and_assoc]

-- Procedural relief confined to EITC implementation for 2015.
-- The next Enterprise Data to Revenue special project report
-- still has to incorporate changes to scope, costs and schedule.
inductive ProjectRule where
  | sam481936or4945or49452 | simm30 | budget2015Section11
  | publicContract12101or121015or12102or121021 | other
  deriving DecidableEq, Repr, ToJson, FromJson

def projectException (y : Nat) (implementsEIC : Bool) (rule : ProjectRule) :=
  implementsEIC && y == 2015 && rule != .other

def projectRevisionDuty (implementsEIC nextEnterpriseSpecialReport : Bool) :=
  implementsEIC && nextEnterpriseSpecialReport

theorem project_limits (i n : Bool) (r : ProjectRule) :
    projectException 2025 i r = false ∧
      (projectException 2015 i r ↔ i ∧ r ≠ .other) ∧
      (projectRevisionDuty i n ↔ i ∧ n) := by simp [projectException,projectRevisionDuty]
end TaxLaw.FilingCredit
