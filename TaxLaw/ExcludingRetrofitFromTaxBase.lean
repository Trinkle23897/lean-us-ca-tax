import TaxLaw.PowerWaterAndConstruction
import TaxLaw.RepairOrMove

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California
open ReturnsAndCollectionLaw (resolve)
open RealEstateLaw (ImprovementEvent)

def retrofitValue (s : String) (e : ImprovementEvent) : Option Nat :=
  (resolve (RealEstateLaw.siteImprovement s) e).bind fun
    | .protectedValue n _ => some n
    | _ => none

def retrofitAnswer (k : String) (x : ImprovementEvent) : Finding :=
  let n := retrofitValue k x
  centsIf n.isSome (n.getD 0) ++
    reviewIf n.isNone "Review applicable project category, 2025 completion and appraisal of qualifying portion."

def workApproved : ImprovementEvent → Option Build.Project
  | .retrofit x .. => some x
  | _ => none

def workTimeline (x : ImprovementEvent) : Finding :=
  let d := ((workApproved x).map (·.complete)).filter (·.valid)
  optionalDate (d.map (Statute.plusDays 30)) ++ optionalDate (d.map (fun y => ISO.afterMonths y 6)) ++
    instructionIf d.isSome "Notify assessor of intent before or within 30 days of completion. Support within six months on BOE procedure."

def fireSystemRows (e : ImprovementEvent) : List Finding :=
  let q := workApproved e
  let purpose := ((q.bind fun t => match t.improvement with | .fire p => some p | _ => none).getD .other)
  let coveredValue := (retrofitValue "74" e).getD 0
  let exitAction := instructionIf (purpose == .exitOrSafeUntilRescue)
  let rule := instructionIf true
  [retrofitAnswer "74" e,
   instructionIf (coveredValue > 0) "Exclude from chapter and supplemental assessments.",
   rule "Use listed hazard controls.",
   instructionIf (purpose == .waterSuppression) "Water sprinkler including domestic supply.",
   instructionIf (purpose == .otherExtinction) "Other suppression including duct or chemical systems.",
   instructionIf (purpose == .detectAndSignal) "Fire detection and signaling including qualifying outside control.",
   exitAction "Either form of safer egress.",
   exitAction "Create or improve escape from fire risk.",
   exitAction "Keep people unable to leave safe until rescue.",
   instructionIf (q.any (·.existingStructure)) "Building already erected at installation.",
   optionalDate (q.map (·.complete)) ++ rule "Completion on or after November 7, 1984 controls regardless of start or permit.",
   instructionIf (q.any fun b => !b.existingStructure) "Deny new building."]

def accessOf (x : ImprovementEvent) := (workApproved x).bind fun p =>
  match p.improvement with | .accessibility a => some a | _ => none

def residentDisabilityWork (e : ImprovementEvent) : List Finding :=
  let q := workApproved e
  let a := accessOf e
  let rule := instructionIf true
  [retrofitAnswer "74.3" e,
   instructionIf (a.any (·.severePermanentResident)) "Permanent resident with diagnosed permanent impairment of employment or substantial major life activity.",
   instructionIf (a.any Build.homeRoute) "Improved access or use of §218 dwelling.",
   instructionIf (a.any (·.specialAdaptationOrMerelyIncidental)) "Limit to special adaptations and merely incidental work.",
   instructionIf (q.any fun p => !p.existingStructure) "Exclude entirely new dwelling from relief.",
   instructionIf (a.any (·.requiredMedicalAndActualWorkStatements)) "Disabled resident, spouse or guardian supplied both statements.",
   rule "Licensed clinician identifies condition and required adaptations.",
   rule "Identify actual necessary work.",
   rule "Assessor may recoup reasonable administration costs.",
   optionalDate (q.map (·.complete)) ++ rule "Completion from June 6, 1990."]

def retrofitSeismicRows (e : ImprovementEvent) : List Finding :=
  let q := workApproved e
  let facts := q.bind fun p => match p.improvement with
    | .seismic fix tech other cert _ => some (fix,tech,other,cert)
    | _ => none
  let (fix,tech,other,cert) := facts.getD (false,false,false,false)
  let rule := instructionIf true
  [retrofitAnswer "74.5" e,
   rule "Apply both seismic categories.",
   instructionIf (!other && (fix || tech)) "Retrofitting or qualifying earthquake mitigation.",
   instructionIf fix "Strengthening or falling hazard control including specified existing-building code components.",
   instructionIf tech "Locally approved seismic technologies under applicable standards.",
   instructionIf cert "Owner, primary contractor, engineer or architect identifies components. Building department reports costs at completion.",
   workTimeline e,
   rule "Do not reappraise qualifying reconstruction until chapter 2 purchase or ownership change."]

def generalDisabilityWork (e : ImprovementEvent) : List Finding :=
  let q := workApproved e
  let a := accessOf e
  let rule := instructionIf true
  [retrofitAnswer "74.6" e,
   instructionIf (a.any (·.accessibilityForSubstantialPhysicalImpairment)) "Physical impairment substantially limits major life activity.",
   instructionIf (a.any Build.homeRoute) "Apply §74.3 instead.",
   instructionIf ((q.any fun p => !p.existingStructure) || a.any (·.entirelyNewAddition)) "New building or entirely new addition outside exclusion.",
   instructionIf (a.any fun p => p.notice.portionIdentifiedByAuthorizedPerson) "Authorized participant identifies qualified access portion.",
   rule "Ramps, wider entries, barrier removal, restrooms, elevators and work meeting applicable ADA and permit-date California access standards.",
   workTimeline e,
   optionalDate (q.map (·.complete)) ++ rule "Completion from June 7, 1994."]

def hazardRemediation (x : ReplacementLaw.Repair) : List Finding :=
  let answer := ReplacementLaw.renovated x
  let exposed := answer.bind id
  let grant := exposed.isSome
  let aligned := ReplacementLaw.invoices x true
  let other := ReplacementLaw.invoices x false
  let d := x.completedAfterRemediation
  let cap := 120*x.fullCashWithoutContamination
  let rule := instructionIf true
  [centsIf grant (100*(aligned+other)-exposed.getD 0) ++ instructionIf (answer.isSome && !grant) "Remediation exclusion unavailable." ++ reviewIf answer.isNone "Verify valuation, loss and chronology.",
   rule "Apply remediation definitions.",
   amountIf (2*x.damageFromRemediation > x.previousFullCash) x.damageFromRemediation,
   rule "Require similar governmental restrictions.",
   centsIf grant cap,
   amountIf grant other,
   centsIf grant (100*aligned-cap),
   centsIf grant (exposed.getD 0) ++ instructionIf grant "Establish §110.1 base on dissimilar or excess work.",
   instructionIf x.evidence.owner "Original owners only including partnerships and entities.",
   dateIf d.valid (Statute.plusDays 30 d) ++ dateIf d.valid (ISO.afterMonths d 6) ++ rule "Submit written intent and supporting evidence by respective deadlines.",
   instructionIf (ReplacementLaw.hasRights x.evidence) "Establish no participation or acquiescence and resolve related-party presumption.",
   instructionIf (ReplacementLaw.qualifiedLand x.evidence) "Prove qualifying state or federal designation.",
   instructionIf (x.specifiedAddressAndBothDates && (!x.apnKnown || x.suppliedAPN)) "Give site and known parcel number.",
   instructionIf x.specifiedAddressAndBothDates "Give purchase and construction completion dates.",
   dateIf (d.valid && d.stamp >= 19950101) d]

def newBuildingAlarm (existing : Bool) : ImprovementEvent :=
  .retrofit ⟨⟨2025,11,7⟩,existing,.fire .detectAndSignal⟩ 6000 6000

theorem fire_exclusion_depends_on_existing_building :
    retrofitValue "74" (newBuildingAlarm true) = some 600000 ∧
    retrofitValue "74" (newBuildingAlarm false) = some 0 := by decide +kernel

theorem access_addition_depends_on_domicile :
    retrofitValue "74.3" (RealEstateLaw.moreAccessible true) = some 1400000 ∧
    retrofitValue "74.6" (RealEstateLaw.moreAccessible false) = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
