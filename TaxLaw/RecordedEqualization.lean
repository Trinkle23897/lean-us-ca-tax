import TaxLaw.SingleRuleBinding
import TaxLaw.BoardExchange
import TaxLaw.HearingOfficer
import TaxLaw.LastEqualized
import TaxLaw.LocalMembers

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedEqualizationQuestion where
  | inspectionCA1602 («interested» : Bool) («officeHours» : Bool)
  | privateSegmentCA1605_4 («deliberationAfterEvidence» : Bool) («tradeSecretPerjuryDeclaration» : Bool) («granted» : Bool) («limitedToSecrets» : Bool)
  | notifyApplicantCA1605_6 («vacated» : Bool) («stipulated» : Bool) («heardByOfficer» : Bool) («days» : Nat)
  | beforeReductionCA1607 («swornAndAnswered» : Bool) («validStipulationAccepted» : Bool) («waiver1608» : Bool)
  | examWaiverCA1608 («requestedInApplication» : Bool) («boardAssessorSatisfied» : Bool) («alreadyConsidered» : Bool) («fullyPresented» : Bool)
  | evidenceCA1609 («relevant» : Bool) («customarilyRelied» : Bool) («comparableSaleTerms» : Bool)
  | protectedMaterialCA1609_6 («lawful408» : Bool) («lawful451» : Bool)
  | presenceCA1610_2 («assessor» : Bool) («deputy» : Bool)
  | knownFalseCA1610_4 («reqOrAuthForReduction» : Bool) («unsworn» : Bool) («willful» : Bool) («knowsFalse» : Bool)
  | noUniformChangeCA1610_6 («entireRoll» : Bool) («increaseDecrease» : Bool)
  | recordingCA1611 («party» : Bool) («ordered» : Date) («finalDay» : Date)
  | feeWithoutLimit800CA1611_6 («properRequest» : Bool) («absent» : Bool) («courtRemandForDefects» : Bool) («reasonableNecessaryAmount» : Nat)
  | paidConflictCA1612_5 («compensated» : Bool) («currentEnumeratedOfficer» : Bool) («sameCounty» : Bool)
  | governmentReviewCA1615 («forGovernment» : Bool) («finalDay» : Date) («commenced» : Date)
  | countyCreatesCA1620 («supervisors» : Bool) («ordinance» : Bool) («countyEqualization» : Bool)
  | boardsCA1621 («deemedNecessary» : Bool) («numberedInOrdinance» : Bool)
  | originalDrawCA1622 («judgeDraws» : Bool) («nominatedEach» : List Nat) («daysAfter» : Nat) («members» : Nat)
  | appointCA1623_1 («ordinance» : Bool) («expiryOrVacancy» : Bool) («eligible» : Bool)
  | recuseCA1624_2 («knowingly» : Bool) («participates» : Bool) («materialConflict» : Bool)
  | removalCA1625 («supervisors» : Bool) («forCause» : Bool)
  | increaseBoardsCA1626_1 («existing» : Bool) («ordinance» : Bool) («firstOctoberMonday» : Bool) («termMonths» : Nat)
  | endBoardsCA1626 («firstSeptemberMonday» : Bool) («pending» : Bool)
  | clerkCA1628 («supervisorsClerk» : Bool) («keepsProceedings» : Bool) («sameFunctions» : Bool)
  | localOfficerCA1636 («qualified1624» : Bool) («appointed» : Bool) («lawJudgeContract» : Bool)
  | legalCounselCA1638 («applicantHasAttorney» : Bool) («assessorUsesCounsel» : Bool)
  | recommendCA1639 («summaryToClerk» : Bool) («recommends» : Bool) («precedential» : Bool)
  | informBindingCA1640 («superseded» : Bool) («reportToBoth» : Bool) («tellsBinding» : Bool)
  | extendedCA1641_2 («objected16244» : Bool) («request16411» : Bool) («taxpayerOrAgent» : Bool) («remaining» : Option Nat)
  | transmitPanelCA1644 («copiesAll» : Bool) («daysAfter» : Nat)
  | oneUnitCA1645_5 («oneOrMoreParcels» : Bool) («contiguous» : Bool) («economicUnit» : Bool)
  | applyChangesCA1646_1 («received1614» : Bool) («immediateCorrection» : Bool)
  | verifiedCA1647 («augustDeadlineMet» : Bool) («swornDuplicate» : Bool) («julyUpdates» : Bool) («yearlyCorrectionsDaysAfterClose» : Nat)
  | showBoardCA1648 («required» : List Nat) («reported» : List Nat)
  | sendCA1649 («prepared» : Bool) («promptlyController» : Bool) («promptlyBoard» : Bool)
  | auditorPenaltyCA1650 («failsRequiredTransmission» : Bool)
  | unsecuredRollCA1651 («completed1646» : Bool) («immediatelyCollector» : Bool)
  deriving Repr, ToJson, FromJson

def recordedEqualizationPlan : RecordedEqualizationQuestion → Plan Finding
  | .inspectionCA1602 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.inspection.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1602",[[predicate d]]⟩
  | .privateSegmentCA1605_4 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyEqualization.privateSegment.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1605.4",[[predicate d]]⟩
  | .notifyApplicantCA1605_6 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyEqualization.notifyApplicant.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1605.6",[[predicate d]]⟩
  | .beforeReductionCA1607 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.beforeReduction.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1607",[[predicate d]]⟩
  | .examWaiverCA1608 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyEqualization.examWaiver.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1608",[[predicate d]]⟩
  | .evidenceCA1609 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := CountyEqualization.evidence.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1609",[[computed d]]⟩
  | .protectedMaterialCA1609_6 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.protectedMaterial.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1609.6",[[predicate d]]⟩
  | .presenceCA1610_2 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.presence.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1610.2",[[predicate d]]⟩
  | .knownFalseCA1610_4 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option String) := CountyEqualization.knownFalse.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1610.4",[[optional d]]⟩
  | .noUniformChangeCA1610_6 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.noUniformChange.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1610.6",[[predicate d]]⟩
  | .recordingCA1611 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.recording.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1611",[[predicate d]]⟩
  | .feeWithoutLimit800CA1611_6 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option Nat) := CountyEqualization.feeWithoutLimit800.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1611.6",[[optional d]]⟩
  | .paidConflictCA1612_5 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.paidConflict.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1612.5",[[predicate d]]⟩
  | .governmentReviewCA1615 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.governmentReview.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1615",[[predicate d]]⟩
  | .countyCreatesCA1620 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.countyCreates.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1620",[[predicate d]]⟩
  | .boardsCA1621 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.boards.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1621",[[predicate d]]⟩
  | .originalDrawCA1622 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyEqualization.originalDraw.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1622",[[predicate d]]⟩
  | .appointCA1623_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.appoint.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1623.1",[[predicate d]]⟩
  | .recuseCA1624_2 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.recuse.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1624.2",[[predicate d]]⟩
  | .removalCA1625 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.removal.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1625",[[predicate d]]⟩
  | .increaseBoardsCA1626_1 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyEqualization.increaseBoards.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1626.1",[[predicate d]]⟩
  | .endBoardsCA1626 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := CountyEqualization.endBoards.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1626",[[computed d]]⟩
  | .clerkCA1628 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.clerk.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1628",[[predicate d]]⟩
  | .localOfficerCA1636 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.localOfficer.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1636",[[predicate d]]⟩
  | .legalCounselCA1638 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.legalCounsel.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1638",[[implication d a1 (a0) rfl]]⟩
  | .recommendCA1639 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.recommend.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1639",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .informBindingCA1640 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.informBinding.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1640",[[predicate d]]⟩
  | .extendedCA1641_2 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := CountyEqualization.extended.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1641.2",[[computed d]]⟩
  | .transmitPanelCA1644 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.transmitPanel.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1644",[[predicate d]]⟩
  | .oneUnitCA1645_5 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.oneUnit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1645.5",[[predicate d]]⟩
  | .applyChangesCA1646_1 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.applyChanges.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1646.1",[[implication d a0 (a1) rfl]]⟩
  | .verifiedCA1647 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyEqualization.verified.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1647",[[predicate d]]⟩
  | .showBoardCA1648 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.showBoard.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1648",[[predicate d]]⟩
  | .sendCA1649 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyEqualization.send.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1649",[[implication d a0 ((a1 && a2)) rfl]]⟩
  | .auditorPenaltyCA1650 a0 =>
    let d : SourceReading.Decision Nat := CountyEqualization.auditorPenalty.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"1650",[alternative d (a0) (1000) (0) rfl]⟩
  | .unsecuredRollCA1651 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyEqualization.unsecuredRoll.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1651",[[implication d a0 (a1) rfl]]⟩

def recordedEqualizationRule := readPlan recordedEqualizationPlan
theorem recordedEqualization_cases (k : String) (x : RecordedEqualizationQuestion) (v : Judgments Finding) :
    resolve (recordedEqualizationRule k) x = some v ↔ permits (recordedEqualizationRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
