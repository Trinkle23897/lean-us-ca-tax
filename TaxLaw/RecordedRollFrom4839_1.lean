import TaxLaw.SingleRuleBinding
import TaxLaw.AssessmentError
import TaxLaw.BoardPetition
import TaxLaw.BoardProperty
import TaxLaw.ExemptAcquisition
import TaxLaw.VoidAssessment
import TaxLaw.WrongProperty

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedRollFrom4839_1Question where
  | erroneousAgainCA4839_1 («redeclared» : Bool) («boardOrder» : Bool)
  | stateClericalCA4876 («recordsEstablishNonjudgment» : Bool) («day» : Date) («atTime» : Date) («limit» : Option Date)
  | stateAuditCA4876_5 («auditedIncorrectTangibleOrHigh» : Bool) («day» : Date) («atTime» : Date) («limit» : Option Date)
  | hearIncreaseCA4877 («increased» : Bool) («hearingOpportunity» : Bool) («noticeDays» : Nat)
  | boardRecordCA4878 («day» : Date) («nature» : String)
  | notifyAuditorCA4879 («situsCountyOrCity» : String)
  | preserveCA4880 («oppositeEntry» : Bool) («filedPublicStatement» : Bool)
  | demandHearing0CA4914 («mailed» : Date) («requested» : Date) («duplicate» : Bool) («oneWithCollector» : Bool)
  | demandHearing1CA4923 («mailed» : Date) («requested» : Date) («duplicate» : Bool) («oneWithCollector» : Bool)
  | unenforceableCA4946 («proofOfDefect» : Bool) («order» : Bool) («taxable» : Bool) («finalCourt» : Bool)
  | cityTaxCA4986_2 («cityGround» : Bool) («countyCollected» : Bool) («cityOrder» : Bool) («attorneyWritten» : Bool)
  | publicForeclosureCA4986_3 («uncollected» : Bool) («proved» : Bool) («boardOrder» : Bool) («legalWritten» : Bool) («coveredBond» : Bool) («cityAcquiredAfterLien» : Bool) («foreclosed» : Bool) («entitledAndInLieuResolution» : Bool)
  | recommendCA4986_4 («welfareBoardDeed» : Bool) («petition» : Bool) («factsTrue» : Bool)
  | needsComplianceCA4987 («exempt» : Bool) («procedureMet» : Bool)
  | againCA4990 («multipleSameAgencyYear» : Bool) («justChargesPaid» : Bool) («certified» : Bool)
  | quietLienCA4990_3 («canceled» : Bool) («defendantStateCountyCity» : Bool)
  | enterBoardCA5012 («day» : Date) («reason» : String)
  | sendNoticeCA5013 («situsAuditor» : String)
  | countyRecordsCA5014 («entered» : Bool) («filedPreservedPublic» : Bool) («necessaryChanges» : Bool)
  | stateLandCA5026 («commissionApplication» : Bool) («noPatentAndPublicCertified» : Bool) («no5029Exception» : Bool) («order» : Bool)
  | deedUnaffectedCA5027 («deededForTaxes» : Bool) («canceled» : Bool)
  | includedAtAuctionCA5028 («publicLandsStateAuction» : Bool) («lienAtSale» : Bool) («excluded» : Bool)
  | continuesCA5064 («taxForPossession» : Nat)
  | lieuCA5071 («petition» : Bool) («baseDay» : Date) («sectionN» : Nat) («firstMeeting» : Date)
  | commissionProofCA5072 («certifiedBase» : Bool) («sectionN» : Nat)
  | toPriceCA5083 («exemptNegotiatedOrEminent» : Bool) («adValoremLien» : Bool)
  | noFiscalTaxCA5085 («exemptListedMethod» : Bool) («betweenLienAndFiscal» : Bool) («yearTax» : Nat)
  | collectFromTransferorCA5087 («boardRule» : Bool) («power» : Bool) («accrued» : Nat)
  | minorCA5089 («authorized» : Bool) («amountFY» : Nat)
  | annualCA721 («inState» : Bool) («taxable» : Bool) («boardXIII19» : Bool)
  | stateValueCA722 («stateAssessed» : Bool) («fy» : Nat) («janFMV» : Nat)
  | unitElectionCA723 («samePrimaryFunction» : Bool) («boardElected» : Bool)
  | businessDayCA724 («day» : Date) («holidays» : List Date)
  | phoneCA725 («periodDays» : Nat) («sameDayCalled» : Bool) («lateOrUnreceived» : Bool)
  | requiredPetitionCA741 («written» : Bool) («specific» : Bool) («deliveredToBoardSacramento» : Bool)
  | leadCA742 («ca» : Bool) («mailedOnRecord» : Bool) («leadDays» : Nat)
  deriving Repr, ToJson, FromJson

def recordedRollFrom4839_1Plan : RecordedRollFrom4839_1Question → Plan Finding
  | .erroneousAgainCA4839_1 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.erroneousAgain.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4839.1",[[predicate d]]⟩
  | .stateClericalCA4876 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := RollRepair.stateClerical.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4876",[[predicate d]]⟩
  | .stateAuditCA4876_5 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := RollRepair.stateAudit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4876.5",[[predicate d]]⟩
  | .hearIncreaseCA4877 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := RollRepair.hearIncrease.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4877",[[implication d a0 ((a1 && a2≥5)) rfl]]⟩
  | .boardRecordCA4878 a0 a1 =>
    let d : SourceReading.Decision (Date × String) := RollRepair.boardRecord.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4878",[[computed d]]⟩
  | .notifyAuditorCA4879 a0 =>
    let d : SourceReading.Decision (String × String) := RollRepair.notifyAuditor.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"4879",[[computed d]]⟩
  | .preserveCA4880 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.preserve.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4880",[[predicate d]]⟩
  | .demandHearing0CA4914 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := RollRepair.demandHearing0.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4914",[[predicate d]]⟩
  | .demandHearing1CA4923 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := RollRepair.demandHearing1.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4923",[[predicate d]]⟩
  | .unenforceableCA4946 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := RollRepair.unenforceable.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4946",[[computed d]]⟩
  | .cityTaxCA4986_2 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option String) := RollRepair.cityTax.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4986.2",[[optional d]]⟩
  | .publicForeclosureCA4986_3 a0 a1 a2 a3 a4 a5 a6 a7 =>
    let d : SourceReading.Decision Bool := RollRepair.publicForeclosure.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5,a6,a7))
    ⟨"4986.3",[[predicate d]]⟩
  | .recommendCA4986_4 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := RollRepair.recommend.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4986.4",[[computed d]]⟩
  | .needsComplianceCA4987 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.needsCompliance.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4987",[[qualified d (a0) a1 rfl]]⟩
  | .againCA4990 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := RollRepair.again.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4990",[[predicate d]]⟩
  | .quietLienCA4990_3 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.quietLien.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4990.3",[[predicate d]]⟩
  | .enterBoardCA5012 a0 a1 =>
    let d : SourceReading.Decision (Date × String) := RollRepair.enterBoard.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5012",[[computed d]]⟩
  | .sendNoticeCA5013 a0 =>
    let d : SourceReading.Decision (String × String) := RollRepair.sendNotice.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5013",[[computed d]]⟩
  | .countyRecordsCA5014 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := RollRepair.countyRecords.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5014",[[predicate d]]⟩
  | .stateLandCA5026 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := RollRepair.stateLand.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"5026",[[computed d]]⟩
  | .deedUnaffectedCA5027 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.deedUnaffected.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5027",[[predicate d]]⟩
  | .includedAtAuctionCA5028 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := RollRepair.includedAtAuction.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5028",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .continuesCA5064 a0 =>
    let d : SourceReading.Decision (Nat × Bool) := RollRepair.continues.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5064",[[computed d]]⟩
  | .lieuCA5071 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option Date) := RollRepair.lieu.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"5071",[[optional d]]⟩
  | .commissionProofCA5072 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.commissionProof.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5072",[[predicate d]]⟩
  | .toPriceCA5083 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.toPrice.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5083",[[predicate d]]⟩
  | .noFiscalTaxCA5085 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := RollRepair.noFiscalTax.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5085",[alternative d (a0 && a1) (a2) (0) rfl]⟩
  | .collectFromTransferorCA5087 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := RollRepair.collectFromTransferor.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5087",[[optional d]]⟩
  | .minorCA5089 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.minor.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5089",[[predicate d]]⟩
  | .annualCA721 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BoardRoll.annual.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"721",[[predicate d]]⟩
  | .stateValueCA722 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Date × Nat × Nat)) := BoardRoll.stateValue.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"722",[[optional d]]⟩
  | .unitElectionCA723 a0 a1 =>
    let d : SourceReading.Decision Bool := BoardRoll.unitElection.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"723",[[predicate d]]⟩
  | .businessDayCA724 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := BoardRoll.businessDay.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"724",[[optional d]]⟩
  | .phoneCA725 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := BoardRoll.phone.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"725",[[computed d]]⟩
  | .requiredPetitionCA741 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BoardRoll.requiredPetition.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"741",[[predicate d]]⟩
  | .leadCA742 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BoardRoll.lead.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"742",[[predicate d]]⟩

def recordedRollFrom4839_1Rule := readPlan recordedRollFrom4839_1Plan
theorem recordedRollFrom4839_1_cases (k : String) (x : RecordedRollFrom4839_1Question) (v : Judgments Finding) :
    resolve (recordedRollFrom4839_1Rule k) x = some v ↔ permits (recordedRollFrom4839_1Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
