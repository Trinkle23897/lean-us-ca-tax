import TaxLaw.ReviewFederalBasics
import TaxLaw.ProviderNetworkDuties
import TaxLaw.PharmacyDisclosureDates

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (NetworkListing missingSite sharesRestricted PharmacyCycle pharmacyReports spendingReference)

inductive Inspector where
  | treasury | labor | health
  deriving Repr, ToJson, FromJson, DecidableEq

structure GuidanceExample where
  priorInvestigation : Bool
  findingOfCompliance : Bool
  disclosesProtectedHealthInfo : Bool
  identifiesAnIndividual : Bool
  illustratesInformationDisclosure : Bool
  involvesNQTLFinding : Bool
  describesViolationsUncovered : Bool
  explainsFinding : Bool
  medicalSurgicalCriteria : List String
  mentalHealthAndSubstanceCriteria : List String
  deriving Repr, ToJson, FromJson

def criterionProvided (xs : List String) :=
  xs.any (fun s => s.toList.any (fun c => !c.isWhitespace))

def usableExample (x : GuidanceExample) :=
  x.priorInvestigation && !x.disclosesProtectedHealthInfo && !x.identifiesAnIndividual &&
    (x.findingOfCompliance || x.describesViolationsUncovered) &&
    (!x.involvesNQTLFinding || (x.explainsFinding && criterionProvided x.medicalSurgicalCriteria &&
      criterionProvided x.mentalHealthAndSubstanceCriteria))

def requiredInspectors := [Inspector.treasury,.labor,.health]

structure ParityGuidance where
  consultedInspectors : List Inspector
  findingSharingAgreements : List Inspector
  soughtStateAgreement : Bool
  examples : List GuidanceExample
  complianceRecommendations : List String
  encouragesInternalControls : Bool
  deriving Repr, ToJson, FromJson

def findingsExemplified (x : ParityGuidance) :=
  let xs := x.examples
  xs.all usableExample && xs.any (·.findingOfCompliance) && xs.any (fun e => !e.findingOfCompliance) &&
    xs.any (·.illustratesInformationDisclosure) && xs.any (·.involvesNQTLFinding)

def parityReportTerms (input : Option ParityGuidance) : Findings :=
  [give (.duty "Treasury, HHS and Labor consult all three inspectors general and issue compliance guidance"),
   give (.right "Consider the 2016 Warning Signs publication and include examples of internal NQTL controls"),
   give (.barred "Disclose protected health or individually identifiable information in the examples"),
   give (.duty "Include disclosure and NQTL examples of findings, describe violations, fully explain both approval criteria"),
   give (.duty "Enter federal interagency agreements and seek State agreements to share findings"),
   give (.duty "Recommend measures for compliance and encourage internal controls")] ++
  withFact "Consultations, agreements and de-identified record of guidance content" input fun x =>
    [test "All federal inspectors consulted" (requiredInspectors.all x.consultedInspectors.contains),
     test "Findings agreements with all three inspectors" (requiredInspectors.all x.findingSharingAgreements.contains),
     test "State sharing agreement sought" x.soughtStateAgreement,
     test "Example categories and required information present" (findingsExemplified x),
     give (.units "Examples failing the source, privacy or content check" (x.examples.filter (!usableExample ·)).length),
     test "Recommendations and internal controls addressed"
       (criterionProvided x.complianceRecommendations && x.encouragesInternalControls)]

def parityExample : GuidanceExample :=
  ⟨true,true,false,false,true,true,false,true,["Prior authorization"],["Prior authorization"]⟩
def parityDocument : ParityGuidance :=
  ⟨requiredInspectors,requiredInspectors,true,
   [parityExample,{parityExample with findingOfCompliance := false,describesViolationsUncovered := true}],
   ["Periodically compare medical necessity criteria"],true⟩

def parityGuidance : Rule := rule parityReportTerms (some parityDocument)

theorem examples_require_privacy_and_both_comparators (e : GuidanceExample)
    (h : e.identifiesAnIndividual = true ∨ e.disclosesProtectedHealthInfo = true ∨
      (e.involvesNQTLFinding = true ∧ e.medicalSurgicalCriteria = [])) :
    usableExample e = false := by
  rcases h with h | h | ⟨h,t⟩ <;> simp_all [usableExample,criterionProvided]

theorem partial_federal_agreement_and_state_outreach :
    requiredInspectors.all ([Inspector.labor,.health].contains) = false ∧
    parityDocument.soughtStateAgreement = true ∧ findingsExemplified parityDocument = true :=
  by decide +kernel

def reportDates (implemented : Date) := (Procedure.months implemented 24, Procedure.months implemented 48)

structure ImpactDates where
  implemented : Date
  interimSent : Option Date
  finalSent : Option Date
  deriving Repr, ToJson, FromJson

def timelyImpact (began deadline : Date) (sent : Option Date) :=
  sent.any (fun d => d.valid && began.stamp ≤ d.stamp && d.stamp ≤ deadline.stamp)

def idrImpact : Rule :=
  rule (fun d : Option ImpactDates =>
    [give (.duty "Treasury, Labor and HHS examine delay and alternative resolution under the 90-day waiting rule"),
     give (.duty "Report to Congress on routine denial, low payment, downcoding or abuse and recommend deterrents")] ++
    withFact "Implementation date of §9816(c)(5)(E)(ii)" (d.filter (fun x => x.implemented.valid))
      fun x =>
        let (interim,finalDue) := reportDates x.implemented
        [give (.date interim),give (.date finalDue),
         test "Interim report timely submitted" (timelyImpact x.implemented interim x.interimSent),
         test "Final report timely submitted" (timelyImpact x.implemented finalDue x.finalSent)])
    (some ⟨⟨2022,4,15⟩,some ⟨2024,4,15⟩,none⟩)

theorem impact_report_anniversaries :
    reportDates ⟨2024,2,29⟩ = (⟨2026,2,28⟩,⟨2028,2,29⟩) ∧
    timelyImpact ⟨2022,4,15⟩ ⟨2024,4,15⟩ (some ⟨2024,4,16⟩) = false :=
  by decide +kernel

structure DirectoryStateRule where
  directory : NetworkListing
  stateLawConcernsHealthcareProviderDirectory : Bool
  deriving Repr, ToJson, FromJson

def directoryTerms (x : DirectoryStateRule) : Findings :=
  [whenTrue x.stateLawConcernsHealthcareProviderDirectory
     (.barred "Construe §9820 to preempt the State directory law"),
   test "Federal cost-sharing limit on the supplied directory facts" (sharesRestricted x.directory),
   whenTrue (sharesRestricted x.directory) (.cents x.directory.normalShareCents)]

def preserveStateDirectoryLaw : Rule := follow "State law's subject and federal directory facts"
  directoryTerms ⟨missingSite,true⟩

theorem federal_limit_independent_of_state_savings (n : NetworkListing) :
    ((directoryTerms ⟨n,true⟩).map judge).tail = ((directoryTerms ⟨n,false⟩).map judge).tail := rfl

def unreported (required reported : List String) :=
  required.eraseDups.filter (fun s => !reported.contains s)

structure StatesOffered where
  cycle : PharmacyCycle
  previousPlanYearStates : List String
  submittedStates : List String
  deriving Repr, ToJson, FromJson

def offeringTerms (x : StatesOffered) : Findings :=
  match (pharmacyReports x.cycle).disclosureDate9825 with
  | none => [whenTrue false (.duty "Submit plan States")]
  | some d =>
    let remaining := unreported x.previousPlanYearStates x.submittedStates
    [give (.date d),give (.duty "Submit every State offered for the preceding plan year to Treasury, HHS and Labor"),
     test "All offered States included" remaining.isEmpty] ++
    remaining.map (fun s => give (.duty ("Include " ++ s)))

def planStates : Rule := follow "2021 or later annual cycle and States offered versus disclosed"
  offeringTerms ⟨spendingReference,["CA","NV","OR"],["CA","OR"]⟩

theorem every_state_once :
    unreported ["CA","NV","NV"] ["CA","CA"] = ["NV"] ∧
    ((offeringTerms ⟨spendingReference,["CA"],["CA"]⟩).map judge)[0]? =
      some (.enacted (.date ⟨2026,6,1⟩)) := by decide +kernel

end TaxLaw.ReviewFederal
