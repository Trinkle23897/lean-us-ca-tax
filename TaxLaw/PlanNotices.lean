import TaxLaw.SurpriseCosts
namespace TaxLaw.HealthPlans
open SourceReading Procedure Merchants Lean
inductive Continuity where
  | seriousComplex | inpatientOrInstitutional | scheduledNonelectiveOrPostop
  | pregnancyTreatment | terminalTreatment | unrelated
  deriving DecidableEq
structure Patient where
  course : Continuity
  triggeringTerminationOrParticipationChange : Bool
  fraudOrQualityExclusion : Bool
  notice : Date
  statusEnds : Date
  elected : Bool
def atRisk (p : Patient) :=
 p.course != .unrelated && p.triggeringTerminationOrParticipationChange && !p.fraudOrQualityExclusion
def transition (p : Patient) := if p.elected && p.notice.stamp≤p.statusEnds.stamp then
 some (p.notice,earlierOf (Examination.add 89 p.notice) p.statusEnds) else none
structure Directory where
  verificationGapDays : Nat
  providerDataUpdateBusinessDays : Nat
  inquiryReplyBusinessDays : Nat
  promptlyInProperWrittenFormat : Bool
  retainedMonths : Nat
  nonparticipantOtherwiseCovered : Bool
  affirmativelyListedOrRepresentedAsParticipating : Bool
def timely (q : Directory) :=
 q.verificationGapDays≤90 && q.providerDataUpdateBusinessDays≤2 &&
     q.inquiryReplyBusinessDays≤1 && q.promptlyInProperWrittenFormat && q.retainedMonths≥24
def limitCharges (q : Directory) :=
 q.nonparticipantOtherwiseCovered && q.affirmativelyListedOrRepresentedAsParticipating
theorem costs_separate (q : Directory) (gap : Nat) :
   limitCharges {q with verificationGapDays:=gap}=limitCharges q := rfl
def ambulanceReports (finalRule : Date) :=
 let first := if finalRule.month==1 && finalRule.day==1 then finalRule.year else finalRule.year+1
 (Examination.add 90 ⟨first,12,31⟩,Examination.add 90 ⟨first+1,12,31⟩)
structure Gag where
  barsProviderSpecificInformation : Bool
  onlyReasonablePublicRestriction : Bool
  barsLawfulDeidentifiedElectronicAccess : Bool
  barsLawfulBusinessAssociateSharing : Bool
def barred (x : Gag) := (x.barsProviderSpecificInformation && !x.onlyReasonablePublicRestriction) ||
   x.barsLawfulDeidentifiedElectronicAccess || x.barsLawfulBusinessAssociateSharing
def transitionOption : Article "US:9818" :=
  ⟨direct atRisk (fun p => ("Timely notice and opportunity to elect same terms.",transition p))⟩
def priceComparisons : Article "US:9819" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (telephoneGuidance,websiteTool,comparisonAsPracticable) := q
    telephoneGuidance && websiteTool && comparisonAsPracticable)⟩
def directory : Article "US:9820" :=
  ⟨onFacts (fun q : Directory =>
     (timely q,limitCharges q,"If protected use participating cost-sharing, deductible and maximum."))⟩
def primaryChoice : Article "US:9822" :=
  ⟨direct (fun q : Bool × Bool × Bool × Bool × Bool => q.1)
    (fun (_pcpDesignated,availableInNetworkPCP,childAvailableParticipatingPediatrician,
        offersObstetricOrGynecologicalCoverage,eligibleWomanSeeksParticipatingSpecialist) =>
    (availableInNetworkPCP,childAvailableParticipatingPediatrician,
       offersObstetricOrGynecologicalCoverage && eligibleWomanSeeksParticipatingSpecialist))⟩
def ambulanceData : Article "US:9823" :=
  ⟨direct (fun promulgatedFinalRule : Date => promulgatedFinalRule.valid) ambulanceReports⟩
def annualAttestation : Article "US:9824" :=
  ⟨onFacts (fun x : Gag => (barred x,"Annual compliance attestation. Existing privacy protections preserved."))⟩
def prescriptionReport : Article "US:9825" :=
  ⟨direct (fun reportingYear : Nat => reportingYear≥2022) (fun year =>
   ((⟨year,6,1⟩ : Date),"Report top 50 by brand frequency, cost and expenditure increase. Include plan and rebate data."))⟩
end TaxLaw.HealthPlans
