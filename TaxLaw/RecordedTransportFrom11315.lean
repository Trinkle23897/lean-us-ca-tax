import TaxLaw.SingleRuleBinding
import TaxLaw.ElectricUse
import TaxLaw.EnergyAccounts
import TaxLaw.ForestProceeds
import TaxLaw.RailDates
import TaxLaw.RailReassessment
import TaxLaw.TimberYield

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedTransportFrom11315Question where
  | escapeCA11315 («entireEscape» : Bool) («underassessmentByMisreport» : Bool) («discovered» : Bool)
  | effectiveCA11318 («wrongfulIntent» : Bool) («year» : Nat) («assessed» : Date) («validNoticeOrBillReceived» : Option Date)
  | interestPeriodCA11319 («year» : Nat) («paid» : Date) («entered» : Date) («boardError» : Bool) («otherThanValuationOpinion» : Bool)
  | informCA11336 («y» : Nat) («includesPlaceAndPeriod» : Bool)
  | closedPortionCA11342 («perjuryDeclaration» : Bool) («harmfulTradeSecrets» : Bool) («boardGrants» : Bool) («evidenceOfSecrets» : Bool)
  | immediateCA11351 («afterLien» : Bool) («delayJeopardy» : Bool) («service» : Date) («filed» : Option Date) («secured» : Bool)
  | emergencyNoticeCA11352 («jeopardyLabel» : Bool) («notice11312» : Bool) («notice11404» : Bool) («explainsImmediateDueAndTenDays» : Bool)
  | securityCA11353 («served» : Date) («filed» : Date) («deposited» : Bool)
  | lateCA11354 («finalUnpaid» : Bool) («taxCents» : Nat) («due» : Date) («paid» : Date)
  | booksCA11652 («taxable» : Bool) («boardRequires» : Bool)
  | railRecordsCA11653 («caLines» : Bool) («necessaryRecords» : Bool) («demanded» : Bool)
  | requestCA11654 («possessesOrControlsCA» : Bool) («boardRequests» : Bool)
  | refundCA11702 («warrant» : Bool) («necessary» : Nat) («deposited» : Nat)
  | meaningCA38102 («contextRequiresOtherwise» : Bool)
  | areaCA38103_1 («timberUseIncludingCompatible» : Bool) («annualAverageCubicFeetPerAcreThousandths» : Nat)
  | treesCA38103 («forestProducts» : Bool) («nurseryStock» : Bool)
  | personsCA38106 («individual» : Bool) («groupActsAsUnit» : Bool) («publicBody» : Bool) («otherListed» : Bool)
  | certifyCA38203 («d» : Date)
  | registerCA38351 («ownerHarvestPlan» : Bool) («mustNotifyForester» : Bool) («christmasTreeOwner» : Bool) («firstTitleExempt» : Bool)
  | booksCA38703 («owner» : Bool) («compliesRegulatoryRecords» : Bool)
  | examineCA38704 («boardOrAuthorizedInWriting» : Bool) («ownerOrOperator» : Bool) («verifyOrDetermine» : Bool)
  | protectedCA38705 («protectedInformation» : Bool) («disclosed» : Bool) («exception38402or38706» : Bool) («otherPermitted» : Bool)
  | assessorCA38706 («timberCountyWrittenRequest» : Bool) («assessorOrDeputyAuthorized» : Bool) («ownCounty» : Bool) («assessorDisclosesProtected» : Bool) («permissibleOtherAssessor408» : Bool)
  | omittedCA38801 («requiredReportOrSupplement» : Bool) («failed» : Bool)
  | fraudCA38802 («obligor» : Bool) («falseOrFraudulent» : Bool) («intent» : Bool)
  | preclusionCA38805 («otherRequirements» : Bool) («previouslyDetermined» : Date) («now» : Date)
  | remitCA38901 («tax» : Nat) («penalty» : Nat) («interest» : Nat)
  | spendingCA38908 («localEntity» : Bool) («receipts38905Or38905_1» : Bool)
  | personsCA40004 («individual» : Bool) («groupActsAsUnit» : Bool) («publicBody» : Bool) («otherListed» : Bool)
  | saleCA40007 («electricalEnergyConsideration» : Bool) («batteryCharge» : Bool) («byKwh» : Bool)
  | consumptionCA40008 («usedByConsumer» : Bool) («utilityReceiptForResale» : Bool)
  | consumerCA40009 («utilityProvided» : Bool) («receivedToUse» : Bool) («redistributeToTenants» : Bool)
  | noticeCA40020 («d» : Date) («separatelyStated» : Bool) («printedRateNotice» : Bool) («firstNoticeAndApplicableRateChange» : Bool)
  | debtCA40021 («required» : Nat) («excess» : Nat) («returned» : Nat)
  | registersCA40172 («engagedUtilityInState» : Bool) («boardFormMet» : Bool)
  | readingsCA40173 («utility» : Bool) («adequateMetersAndRecords» : Bool)
  deriving Repr, ToJson, FromJson

def recordedTransportFrom11315Plan : RecordedTransportFrom11315Question → Plan Finding
  | .escapeCA11315 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Railcars.escape_11315.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11315",[[predicate d]]⟩
  | .effectiveCA11318 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Railcars.effective_11318.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"11318",[[predicate d]]⟩
  | .interestPeriodCA11319 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option (Date × Date)) := Railcars.interestPeriod_11319.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"11319",[[optional d]]⟩
  | .informCA11336 a0 a1 =>
    let d : SourceReading.Decision (Date × Bool) := Railcars.inform_11336.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11336",[[computed d]]⟩
  | .closedPortionCA11342 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Railcars.closedPortion_11342.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"11342",[[predicate d]]⟩
  | .immediateCA11351 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option (Date × Option Date)) := Railcars.immediate_11351.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"11351",[[optional d]]⟩
  | .emergencyNoticeCA11352 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Railcars.emergencyNotice_11352.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"11352",[[predicate d]]⟩
  | .securityCA11353 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Railcars.security_11353.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11353",[[predicate d]]⟩
  | .lateCA11354 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option (Nat × Date × Date)) := Railcars.late_11354.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"11354",[[optional d]]⟩
  | .booksCA11652 a0 a1 =>
    let d : SourceReading.Decision Bool := Railcars.books_11652.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11652",[[predicate d]]⟩
  | .railRecordsCA11653 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := Railcars.railRecords_11653.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11653",[[computed d]]⟩
  | .requestCA11654 a0 a1 =>
    let d : SourceReading.Decision Bool := Railcars.request_11654.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11654",[[predicate d]]⟩
  | .refundCA11702 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := Railcars.refund_11702.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11702",[[computed d]]⟩
  | .meaningCA38102 a0 =>
    let d : SourceReading.Decision Bool := Utilities.meaning_38102.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"38102",[[predicate d]]⟩
  | .areaCA38103_1 a0 a1 =>
    let d : SourceReading.Decision Bool := Utilities.area_38103_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"38103.1",[[predicate d]]⟩
  | .treesCA38103 a0 a1 =>
    let d : SourceReading.Decision Bool := Utilities.trees_38103.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"38103",[[predicate d]]⟩
  | .personsCA38106 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Utilities.persons_38106.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"38106",[[predicate d]]⟩
  | .certifyCA38203 a0 =>
    let d : SourceReading.Decision (Date × Date) := Utilities.certify_38203.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"38203",[[computed d]]⟩
  | .registerCA38351 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Utilities.register_38351.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"38351",[[predicate d]]⟩
  | .booksCA38703 a0 a1 =>
    let d : SourceReading.Decision Bool := Utilities.books_38703.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"38703",[[qualified d (a0) a1 rfl]]⟩
  | .examineCA38704 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Utilities.examine_38704.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"38704",[[predicate d]]⟩
  | .protectedCA38705 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Utilities.protected_38705.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"38705",[[predicate d]]⟩
  | .assessorCA38706 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Nat) := Utilities.assessor_38706.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"38706",[[computed d]]⟩
  | .omittedCA38801 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat)) := Utilities.omitted_38801.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"38801",[[optional d]]⟩
  | .fraudCA38802 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat)) := Utilities.fraud_38802.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"38802",[[optional d]]⟩
  | .preclusionCA38805 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Utilities.preclusion_38805.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"38805",[[predicate d]]⟩
  | .remitCA38901 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := Utilities.remit_38901.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"38901",[[computed d]]⟩
  | .spendingCA38908 a0 a1 =>
    let d : SourceReading.Decision Bool := Utilities.spending_38908.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"38908",[[predicate d]]⟩
  | .personsCA40004 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Utilities.persons_40004.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"40004",[[predicate d]]⟩
  | .saleCA40007 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Utilities.sale_40007.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"40007",[[predicate d]]⟩
  | .consumptionCA40008 a0 a1 =>
    let d : SourceReading.Decision Bool := Utilities.consumption_40008.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"40008",[[qualified d (a0) a1 rfl]]⟩
  | .consumerCA40009 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Utilities.consumer_40009.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"40009",[[predicate d]]⟩
  | .noticeCA40020 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Utilities.notice_40020.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"40020",[[predicate d]]⟩
  | .debtCA40021 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := Utilities.debt_40021.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"40021",[[computed d]]⟩
  | .registersCA40172 a0 a1 =>
    let d : SourceReading.Decision Bool := Utilities.registers_40172.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"40172",[[qualified d (a0) a1 rfl]]⟩
  | .readingsCA40173 a0 a1 =>
    let d : SourceReading.Decision Bool := Utilities.readings_40173.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"40173",[[qualified d (a0) a1 rfl]]⟩

def recordedTransportFrom11315Rule := readPlan recordedTransportFrom11315Plan
theorem recordedTransportFrom11315_cases (k : String) (x : RecordedTransportFrom11315Question) (v : Judgments Finding) :
    resolve (recordedTransportFrom11315Rule k) x = some v ↔ permits (recordedTransportFrom11315Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
