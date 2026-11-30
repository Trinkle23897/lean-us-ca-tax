import TaxLaw.SingleRuleBinding
import TaxLaw.AdviserFiles
import TaxLaw.AgencyRecords
import TaxLaw.AppealStay
import TaxLaw.BeneficialRecords
import TaxLaw.CoalBenefits
import TaxLaw.CourtProceeding
import TaxLaw.CoverageFields
import TaxLaw.FailureToPay
import TaxLaw.FederalTaxJudges
import TaxLaw.ForeignFacts
import TaxLaw.PublicTaxData
import TaxLaw.StatementPair
import TaxLaw.TaxCommittee
import TaxLaw.TrustRecipients

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedProcedureFromUS7442Question where
  | grantJurisdictionUS7442 («title26» : Bool) («irc1939ChOneToFour» : Bool) («revenue1926TitlesTwoThree» : Bool) («laterThan19260226» : Bool)
  | sitAtUS7445 («placeWithinUS» : Bool)
  | evidenceRulesUS7453 («actually7436cOr7463» : Bool)
  | hearingNoticeUS7458 («divisionOpportunityGiven» : Bool) («chiefSpecificallyOrders» : Bool)
  | publishedProofUS7462 («authorizedPublication» : Bool)
  | administrativeAuthorityUS7470 («availableUnderManagementLawOfUSCourt» : Bool) («inconsistentHere» : Bool)
  | spendingUS7472 («functionallyNecessary» : Bool)
  | recordChargeUS7474 («requestedTranscriptOrCopy» : Nat) («districtClerkLawFee» : Nat)
  | changeSecretaryUS7484 («pendingDuringChange» : Bool)
  | concessionCA19702 («requestApprovedByFTB» : Bool)
  | omittedReturnCA19703 («certificateOfFailureByFTB» : Bool)
  | limitationCACA19704 («committed» : Date)
  | staffUS8004 («exceptionByLaw» : Bool)
  | paidUS8005 («cost» : Nat) («chairOrViceVoucher» : Bool)
  | exclusiveCoalUS9708 («whenArising» : Date)
  | disregardUS9722 («principalPurposeAvoiding99» : Bool) («withDeal» : Nat) («withoutDeal» : Nat)
  | committeeCA19546 («legislativelyAppointedCommitteeRequest» : Bool) («particularsDisclosed» : Bool) («officer» : Bool) («coveredCrime» : Bool)
  | juriesCA19548_4 («residentStateFilerCCP197» : Bool)
  | governmentCostsCA19562 («authorizedGovernmentAccess» : Bool) («reasonableServiceCost» : Nat)
  | statisticsCA19563 («statisticsPreventingIdentification» : Bool) («deductibleCorporateDividendPercentage» : Bool)
  | otherCollectionsCA19566 («dataForIncomeActs» : Bool)
  | individualRecordsCA19570 («determinationOfSpecifiedActualOrPossibleLiability» : Bool)
  | eachFundUS6032 («bankMaintainsCommonTrust» : Bool)
  | assignmentUS6038E («assignmentElectedByForeignProducer» : Nat)
  | oilRecordsUS6117 («gasOrOilInspection» : Bool)
  | othersUS6723 («unresolvedFailuresOneYear» : Nat)
  | certificationCA19141 («certifiedUnder» : Nat) («decertified» : Bool)
  deriving Repr, ToJson, FromJson

def recordedProcedureFromUS7442Plan : RecordedProcedureFromUS7442Question → Plan Finding
  | .grantJurisdictionUS7442 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Proceedings.grantJurisdiction.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"US:7442",[[predicate d]]⟩
  | .sitAtUS7445 a0 =>
    let d : SourceReading.Decision (String × Bool) := Proceedings.sitAt.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7445",[[computed d]]⟩
  | .evidenceRulesUS7453 a0 =>
    let d : SourceReading.Decision (String × String) := Proceedings.evidenceRules.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7453",[[computed d]]⟩
  | .hearingNoticeUS7458 a0 a1 =>
    let d : SourceReading.Decision (String × Bool) := Proceedings.hearingNotice.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:7458",[[computed d]]⟩
  | .publishedProofUS7462 a0 =>
    let d : SourceReading.Decision String := Proceedings.publishedProof.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7462",[[computed d]]⟩
  | .administrativeAuthorityUS7470 a0 a1 =>
    let d : SourceReading.Decision Bool := Proceedings.administrativeAuthority.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:7470",[[qualified d (a0) a1 rfl]]⟩
  | .spendingUS7472 a0 =>
    let d : SourceReading.Decision String := Proceedings.spending.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7472",[[computed d]]⟩
  | .recordChargeUS7474 a0 a1 =>
    let d : SourceReading.Decision Bool := Proceedings.recordCharge.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:7474",[[predicate d]]⟩
  | .changeSecretaryUS7484 a0 =>
    let d : SourceReading.Decision String := Proceedings.changeSecretary.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7484",[[computed d]]⟩
  | .concessionCA19702 a0 =>
    let d : SourceReading.Decision String := Proceedings.concession.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19702",[[computed d]]⟩
  | .omittedReturnCA19703 a0 =>
    let d : SourceReading.Decision String := Proceedings.omittedReturn.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19703",[[computed d]]⟩
  | .limitationCACA19704 a0 =>
    let d : SourceReading.Decision Date := Proceedings.limitationCA.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19704",[[computed d]]⟩
  | .staffUS8004 a0 =>
    let d : SourceReading.Decision String := AgencyFunds.staff.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:8004",[[computed d]]⟩
  | .paidUS8005 a0 a1 =>
    let d : SourceReading.Decision ((Nat × Nat) × (Nat × Nat) × String) := AgencyFunds.paid.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:8005",[[computed d]]⟩
  | .exclusiveCoalUS9708 a0 =>
    let d : SourceReading.Decision String := AgencyFunds.exclusiveCoal.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:9708",[[computed d]]⟩
  | .disregardUS9722 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Nat) := AgencyFunds.disregard.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:9722",[[computed d]]⟩
  | .committeeCA19546 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (String × Bool) := DataSharing.committee.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"19546",[[computed d]]⟩
  | .juriesCA19548_4 a0 =>
    let d : SourceReading.Decision String := DataSharing.juries.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19548.4",[[computed d]]⟩
  | .governmentCostsCA19562 a0 a1 =>
    let d : SourceReading.Decision (String × Nat) := DataSharing.governmentCosts.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"19562",[[computed d]]⟩
  | .statisticsCA19563 a0 a1 =>
    let d : SourceReading.Decision Bool := DataSharing.statistics.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"19563",[[predicate d]]⟩
  | .otherCollectionsCA19566 a0 =>
    let d : SourceReading.Decision String := DataSharing.otherCollections.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19566",[[computed d]]⟩
  | .individualRecordsCA19570 a0 =>
    let d : SourceReading.Decision String := DataSharing.individualRecords.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19570",[[computed d]]⟩
  | .eachFundUS6032 a0 =>
    let d : SourceReading.Decision String := ReturnsData.eachFund.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6032",[[computed d]]⟩
  | .assignmentUS6038E a0 =>
    let d : SourceReading.Decision String := ReturnsData.assignment.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6038E",[[computed d]]⟩
  | .oilRecordsUS6117 a0 =>
    let d : SourceReading.Decision Nat := ReturnsData.oilRecords.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6117",[[computed d]]⟩
  | .othersUS6723 a0 =>
    let d : SourceReading.Decision Nat := Preparers.others.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6723",[[computed d]]⟩
  | .certificationCA19141 a0 a1 =>
    let d : SourceReading.Decision (Nat × Bool × String) := Preparers.certification.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"19141",[[computed d]]⟩

def recordedProcedureFromUS7442Rule := readPlan recordedProcedureFromUS7442Plan
theorem recordedProcedureFromUS7442_cases (k : String) (x : RecordedProcedureFromUS7442Question) (v : Judgments Finding) :
    resolve (recordedProcedureFromUS7442Rule k) x = some v ↔ permits (recordedProcedureFromUS7442Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
