import TaxLaw.SingleRuleBinding
import TaxLaw.AircraftRoll
import TaxLaw.CountyDisclosures
import TaxLaw.ForestParcels
import TaxLaw.HorseScope
import TaxLaw.LocalAppraiser
import TaxLaw.OpenValuation
import TaxLaw.ProtectedAcres

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedValuationFrom648Question where
  | unsecuredDescriptionCA648 («districtEligible» : Bool) («written» : Bool) («firstMondayOfMonth» : Nat) («primaryPlace623» : Bool)
  | copiesCA649 («taxingAgency» : Bool) («qualifyingRoll» : Bool) («suppliedCost» : Nat)
  | limitedAppraiserCA673 («newEligible» : Bool) («examinationQualifiedOrFoundCompetentOrAssessor» : Bool) («renewal» : Bool) («months» : Nat)
  | limitedAnalystCA677 («newlyEligible» : Bool) («assessor» : Bool) («renewal» : Bool) («months» : Nat)
  | interimAnalystCA678 («incumbentDecisionMaker» : Bool) («assessor» : Bool) («renewal» : Bool) («months» : Nat)
  | canPrepareCA679 («onlyPrepares» : Bool) («responsibleDecisions» : Bool)
  | optInCA680 («recommendedByAssessor» : Bool) («adoptedResolution» : Bool)
  | agEasementCA422_5 («openSpace» : Bool) («easement10211» : Bool)
  | mustUse435CA423_9 («timberZoned» : Bool) («open51240» : Bool)
  | mayModifyCA424 («party» : Bool) («existingAgreementOrScenicDeed» : Bool) («alignsWith422» : Bool)
  | mayIncludeMineralsCA427 («assessmentOfOpenSpace» : Bool) («minesMineralsOrQuarriesPresent» : Bool)
  | noResidenceCA428 («wouldQualify» : Bool) («residence» : Bool) («reasonableSite» : Bool)
  | bearingCropsCA429 («enforced» : Bool) («fruitNutTreesOrVines» : Bool) («exempt» : Bool) («landIncome» : Nat) («treeIncome» : Nat)
  | bestAgUseCA430 («enforced» : Bool) («agricultural» : Bool) («rebutted» : Bool)
  | priorSubmissionCA430_5 («signedOn» : Date) («accepted» : Date) («recorded» : Date) («lien» : Date) («proposalOrReferral» : Date)
  | designationCA433 («zoned» : Bool) («description» : String)
  | provisionalGradingCA434 («consulted» : Bool) («classes» : Nat) («instructions» : Date) («graded» : Date)
  | advisoryCA434_2 («daysAfterEffectiveDate» : Nat) («appointed431» : Bool)
  | exemptTreesCA436 («fyStart» : Nat) («timber431» : Bool) («zoned» : Bool) («standing» : Bool)
  | qualifiesCA439_1 («governmentCodeQualification» : Bool) («contract» : Bool)
  | restrictionCA439 («statutoryHistoricContract» : Bool) («effective» : Bool)
  | historicRecordCA439_4 («signedOn» : Date) («accepted» : Date) («recorded» : Date) («lien» : Date)
  | exteriorCA5304 («insideBoundary» : Bool) («cededUS» : Bool)
  | guideValueCA5363 («prescribed» : Bool) («customInfluences» : Bool)
  | reviewCommercialCA5364 («publicHearing» : Bool) («reviewed» : Bool) («approved» : Bool)
  | ownerStatementCA5365 («requested» : Bool)
  | airportOwnerCA5366 («lienDate» : Date) («statisticalDeadline» : Date)
  | movementsCA5368 («requested» : Bool)
  | equalSchoolCA5454 («both» : Bool) («pool» : Nat)
  | educationCA5455 («elementary» : Bool) («high» : Bool)
  | uniformHorseCA5701 («arabian» : Bool)
  | personCA5704 («ownerAgent» : Bool) («claimsPossessesControls» : Bool) («requested» : Bool)
  | yearDaysCA5706 («year» : Nat)
  | priorYearCA5707 («y» : Nat)
  | maleCA5710 («distinctMaresTwoYears» : Nat)
  | broodCA5711 («mare» : Bool) («priorDays» : Nat)
  deriving Repr, ToJson, FromJson

def recordedValuationFrom648Plan : RecordedValuationFrom648Question → Plan Finding
  | .unsecuredDescriptionCA648 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option (Nat × Bool)) := CountyMarket.unsecuredDescription.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"648",[[optional d]]⟩
  | .copiesCA649 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := CountyMarket.copies.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"649",[[optional d]]⟩
  | .limitedAppraiserCA673 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyMarket.limitedAppraiser.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"673",[[predicate d]]⟩
  | .limitedAnalystCA677 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyMarket.limitedAnalyst.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"677",[[predicate d]]⟩
  | .interimAnalystCA678 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyMarket.interimAnalyst.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"678",[[predicate d]]⟩
  | .canPrepareCA679 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.canPrepare.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"679",[[qualified d (a0) a1 rfl]]⟩
  | .optInCA680 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.optIn.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"680",[[predicate d]]⟩
  | .agEasementCA422_5 a0 a1 =>
    let d : SourceReading.Decision Bool := RestrictedLand.agEasement.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"422.5",[[predicate d]]⟩
  | .mustUse435CA423_9 a0 a1 =>
    let d : SourceReading.Decision Bool := RestrictedLand.mustUse435.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"423.9",[[qualified d (a0) a1 rfl]]⟩
  | .mayModifyCA424 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := RestrictedLand.mayModify.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"424",[[predicate d]]⟩
  | .mayIncludeMineralsCA427 a0 a1 =>
    let d : SourceReading.Decision Bool := RestrictedLand.mayIncludeMinerals.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"427",[[predicate d]]⟩
  | .noResidenceCA428 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := RestrictedLand.noResidence.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"428",[[predicate d]]⟩
  | .bearingCropsCA429 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := RestrictedLand.bearingCrops.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"429",[[optional d]]⟩
  | .bestAgUseCA430 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := RestrictedLand.bestAgUse.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"430",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .priorSubmissionCA430_5 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := RestrictedLand.priorSubmission.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"430.5",[[predicate d]]⟩
  | .designationCA433 a0 a1 =>
    let d : SourceReading.Decision Bool := RestrictedLand.designation.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"433",[[predicate d]]⟩
  | .provisionalGradingCA434 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := RestrictedLand.provisionalGrading.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"434",[[predicate d]]⟩
  | .advisoryCA434_2 a0 a1 =>
    let d : SourceReading.Decision Bool := RestrictedLand.advisory.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"434.2",[[predicate d]]⟩
  | .exemptTreesCA436 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := RestrictedLand.exemptTrees.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"436",[[computed d]]⟩
  | .qualifiesCA439_1 a0 a1 =>
    let d : SourceReading.Decision Bool := RestrictedLand.qualifies.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"439.1",[[predicate d]]⟩
  | .restrictionCA439 a0 a1 =>
    let d : SourceReading.Decision Bool := RestrictedLand.restriction.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"439",[[predicate d]]⟩
  | .historicRecordCA439_4 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := RestrictedLand.historicRecord.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"439.4",[[predicate d]]⟩
  | .exteriorCA5304 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := SpecialAssets.exterior.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5304",[[computed d]]⟩
  | .guideValueCA5363 a0 a1 =>
    let d : SourceReading.Decision Bool := SpecialAssets.guideValue.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5363",[[qualified d (a0) a1 rfl]]⟩
  | .reviewCommercialCA5364 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := SpecialAssets.reviewCommercial.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5364",[[predicate d]]⟩
  | .ownerStatementCA5365 a0 =>
    let d : SourceReading.Decision (Option String) := SpecialAssets.ownerStatement.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5365",[[optional d]]⟩
  | .airportOwnerCA5366 a0 a1 =>
    let d : SourceReading.Decision (Date × Date) := SpecialAssets.airportOwner.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5366",[[computed d]]⟩
  | .movementsCA5368 a0 =>
    let d : SourceReading.Decision (Option String) := SpecialAssets.movements.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5368",[[optional d]]⟩
  | .equalSchoolCA5454 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := SpecialAssets.equalSchool.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5454",[[optional d]]⟩
  | .educationCA5455 a0 a1 =>
    let d : SourceReading.Decision Bool := SpecialAssets.education.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5455",[[predicate d]]⟩
  | .uniformHorseCA5701 a0 =>
    let d : SourceReading.Decision Nat := SpecialAssets.uniformHorse.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5701",[alternative d (a0) (4) (3) rfl]⟩
  | .personCA5704 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := SpecialAssets.person.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5704",[[computed d]]⟩
  | .yearDaysCA5706 a0 =>
    let d : SourceReading.Decision (Date × Date) := SpecialAssets.yearDays.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5706",[[computed d]]⟩
  | .priorYearCA5707 a0 =>
    let d : SourceReading.Decision Nat := SpecialAssets.priorYear.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5707",[[computed d]]⟩
  | .maleCA5710 a0 =>
    let d : SourceReading.Decision Bool := SpecialAssets.male.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5710",[[predicate d]]⟩
  | .broodCA5711 a0 a1 =>
    let d : SourceReading.Decision Bool := SpecialAssets.brood.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5711",[[predicate d]]⟩

def recordedValuationFrom648Rule := readPlan recordedValuationFrom648Plan
theorem recordedValuationFrom648_cases (k : String) (x : RecordedValuationFrom648Question) (v : Judgments Finding) :
    resolve (recordedValuationFrom648Rule k) x = some v ↔ permits (recordedValuationFrom648Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
