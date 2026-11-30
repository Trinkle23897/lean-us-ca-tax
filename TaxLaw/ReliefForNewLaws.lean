import TaxLaw.ReadingEveryParagraph
import TaxLaw.CaliforniaProcedureScope
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
structure FirstYear where
  part75Or10Or102Or11OrNewPart : Bool
  completeNewBenefitProgramPenaltyOrRequirement : Bool
  firstOperativeYear : Bool
  substantialAccidentalNoncomplianceByClass : Bool
  paidConsistentWithElectionOnTime : Bool
  filedOnTimeIncludingExtensions : Bool
  correctingEarlierElection : Bool
  substantialEvidenceWithOriginalReturn : Bool
  waiverOfPenalty : Bool
  executiveOfficerRecommended : Bool
  resolutionGivesTimeTermsAndMethod : Bool
  affirmativeMembers : Nat
  adoptedAfterActAndLimitationsOpen : Bool
  coveredByResolution : Bool
  deriving Repr,ToJson,FromJson

structure AffiliateRemedy where
  part11ContractWithTimelyOriginalAndPayment : Bool
  electionImperiledByAffiliateNeitherParentNorSubsidiary : Bool
  agreesContractAndAllConsistentAmounts : Bool
  agreesWaiverForYearsWithoutTimelyElection : Bool
  taxOnContract : Nat
  taxOnWaiver : Nat
  deriving Repr,ToJson,FromJson

def applicableMeasure (a : AffiliateRemedy) :=
  (a.agreesContractAndAllConsistentAmounts && a.taxOnContract ≥ a.taxOnWaiver) ||
  (a.agreesWaiverForYearsWithoutTimelyElection && a.taxOnWaiver ≥ a.taxOnContract)
def deemedValidation (a : AffiliateRemedy) :=
  a.part11ContractWithTimelyOriginalAndPayment &&
   a.electionImperiledByAffiliateNeitherParentNorSubsidiary && applicableMeasure a

def permittedCorrection (q : FirstYear) := q.correctingEarlierElection && q.substantialEvidenceWithOriginalReturn
def lawfulResolution (q : FirstYear) :=
  q.executiveOfficerRecommended && q.resolutionGivesTimeTermsAndMethod && q.affirmativeMembers==3 &&
   q.adoptedAfterActAndLimitationsOpen
def eligibleFirstYear (q : FirstYear) :=
  q.part75Or10Or102Or11OrNewPart && q.completeNewBenefitProgramPenaltyOrRequirement &&
   q.firstOperativeYear && q.substantialAccidentalNoncomplianceByClass &&
   q.paidConsistentWithElectionOnTime && q.filedOnTimeIncludingExtensions &&
   (q.waiverOfPenalty || permittedCorrection q)

inductive FirstYearCases where
 | newProgram (general : FirstYear) (affiliate : AffiliateRemedy)
 | cureWatersEdge (elected25111 limits19057And19306Open approved overlapsYear : Bool)
                 (taxableYear : Nat) (perfected18405 : Bool)
 deriving Repr,ToJson,FromJson

def firstRelief : FirstYearCases → Plan ProcessEffect
 | .newProgram q a =>
   ⟨"18405",[
     [clause (eligibleFirstYear q) False .exerciseDiscretion],
     [clause (eligibleFirstYear q ∧ lawfulResolution q ∧ q.coveredByResolution) False .grant],
     [clause True False (.condition (lawfulResolution q))],
     [directs True False "Use the section's definitions of new laws, perfection and inadvertent noncompliance."],
     [clause True False (.condition q.completeNewBenefitProgramPenaltyOrRequirement)],
     [clause True False (.condition (permittedCorrection q))],
     [clause (deemedValidation a) False .grant,
      clause (deemedValidation a) False (.specifiedAmount (max a.taxOnContract a.taxOnWaiver))],
     [clause True False (.condition q.adoptedAfterActAndLimitationsOpen)]]⟩
 | .cureWatersEdge prior openTime approved overlap year already =>
   let excepted := year==1988 && already
   ⟨"18405.1",[
     [clause (prior ∧ openTime) excepted .exerciseDiscretion,
      directs (prior ∧ openTime ∧ approved ∧ overlap) excepted
         "Each overlapping group taxpayer's limitation period remains open for consistent claims and deficiencies."],
     [clause True False (.condition excepted)]]⟩

def waiverCase (agrees : Bool) : FirstYearCases :=
   .newProgram ⟨true,false,false,false,true,true,true,true,false,false,false,0,false,false⟩
               ⟨true,true,!agrees,agrees,15000,17500⟩

theorem validation_independent_of_resolution (q : FirstYear) (a : AffiliateRemedy) :
    claimAt (decidePlan (firstRelief (.newProgram q a))) 6 0 = some (.enacted .grant) ↔ deemedValidation a := by
  rw [decision_at]
  change some (judge (clause (deemedValidation a) False ProcessEffect.grant)) = some _ ↔ _
  rw [Option.some.injEq,(three_judgments _ _).1]
  simp [clause]

theorem higher_tax_condition :
    claimAt (decidePlan (firstRelief (waiverCase true))) 6 1=some (.enacted (.specifiedAmount 17500)) ∧
    claimAt (decidePlan (firstRelief (waiverCase false))) 6 0=some .unmet := by decide +kernel


abbrev FirstYearCasesOutcome := Judgments ProcessEffect
abbrev newStateLawRule := readPlan firstRelief

theorem newStateLaw_cases (k : String) (x : FirstYearCases) (v : FirstYearCasesOutcome) :
    resolve (newStateLawRule k) x=some v ↔ permits (newStateLawRule k) x v :=
  prescribed_effect (newStateLawRule k) x v
end TaxLaw.HouseholdCreditsLaw
