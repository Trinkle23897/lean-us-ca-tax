import TaxLaw.SingleRuleBinding
import TaxLaw.CollectionAlternate
import TaxLaw.CollectorBooks
import TaxLaw.ParcelPartition
import TaxLaw.PaymentForms
import TaxLaw.PenaltyWindow
import TaxLaw.ReplicatedTax
import TaxLaw.SmallBalances

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedPropertyCollectionQuestion where
  | coinsCA2502 («legalOrReceivable» : Bool) («refusedPropertyCoins» : Bool)
  | eftCA2503_1 («paperOrigin» : Bool) («terminalPhoneComputerOrTape» : Bool) («accountOrder» : Bool)
  | specialFundsCA2503 («specialLevy» : Bool) («paysAsDirected» : Bool)
  | bankDepositCA2507 («dailyDirect» : Bool) («dailyBank» : Bool) («total» : Nat) («cashierChecksIntoTreasury» : Nat)
  | refundBankCA2508 («returned» : Bool) («inCashiersCheck» : Bool) («cents» : Nat)
  | warrantOrderCA2511 («matchesYearAndCounty» : Bool) («registrationOrder» : Bool) («votes» : Nat) («allMembers» : Nat) («amount» : Nat) («bill» : Nat)
  | notePenaltyCA2516 («transfereeFails480» : Bool) («added» : Date) («penalty» : Nat)
  | collectAllCA2602 («collector» : Bool) («propertyTaxesDue» : Nat)
  | initialChargeCA2603 («localExtended» : Nat) («boardExtended» : Nat)
  | subsequentChargeCA2604 («delivered» : Bool) («taxesAdded» : Nat) («current» : Nat)
  | publicationCA2610 («countyPaper» : Bool) («weeklyForTwo» : Bool) («minimumSitesPerTownship» : Nat)
  | thirdPartyBillCA2610_6 («sentAuthorized» : Bool) («infoCopyIdentifiesOriginalAndDisclaimsBill» : Bool)
  | dischargeFilingCA2611_1 («countyCollectorDue» : Bool) («verified» : Bool) («govCodeCompliant» : Bool)
  | orderAmountCA2611_3 («discharged» : Bool) («officerCharge» : Nat) («amount» : Nat)
  | markDefaultCA2612 («priorDefault» : Bool) («writtenNotice» : Bool)
  | substituteCA2612_6 («replacedSeparateDescriptionsValues» : Bool) («recomputedTaxPenalty» : Bool) («notifiedCollector» : Bool)
  | placeCA2613 («atOffice» : Bool) («otherAuthorizedByTimelyOrder» : Bool) («countyOptionRetained» : Bool)
  | entryOnRollCA2614 («paid» : Date) («recordedOpposite» : Option Date)
  | listsCA2614_5 («supervisorResolution» : Bool) («machineListsFactAndDate» : Bool)
  | ineligibilityNoticeCA2615_5 («taxBill» : Bool) («priorHomeowner» : Bool) («transferredSinceLien» : Bool) («priorYearClaim» : Bool) («received» : Bool) («nowIneligible» : Bool)
  | defaultDetailsCA2624 («secondDelinquency» : Bool) («preparedCompleteAlphabeticOrNumeric» : Bool)
  | auditorReportCA2628 («byAug10» : Bool) («secured» : Bool) («delinquentIfPrepared» : Bool) («auditAccess» : Bool)
  | oathCA2629 («auditorAdministered» : Bool) («writtenSubscribed» : Bool) («confirmsCredits» : Bool)
  | creditAtFinalCA2630 («charges» : List Nat) («payments» : List Nat)
  | personalExposureCA2632 («days» : Nat) («totalCharged» : Nat)
  | officeSuitCA2633 («trigger2632» : Bool) («neglectByDA» : Bool) («demandedByControllerOrBoard» : Bool)
  | initialEvidenceCA2634 («originalOrCertified» : Bool) («showsUnpaid» : Bool) («rebutted» : Bool)
  | delinquentRollCA2707 («afterSecond» : Bool) («alphaOrNumeric» : Bool) («allAffected» : Bool)
  | retentionBurdenCA2780 («replicated» : Bool) («overTwoMonths» : Bool)
  | identityCA2780_5 («onBehalf» : Bool) («earmarked» : Bool) («paidSameTax» : Bool) («equalAmount» : Bool)
  | wrongStubCA2783 («wrongInstruction» : Bool) («noDirection» : Bool) («reasonable» : Bool)
  | remainderCA2812 («whole» : Nat) («lienPaid» : Nat)
  | auditPartCA2824 («assessorSent» : Bool) («auditorEnteredDescriptionsAndValues» : Bool) («computed» : Bool)
  | eliminateCA2851 («secondDelinquent» : Bool) («elected» : Bool) («certifiedList» : Bool)
  | bookCA2853 («alternative» : Bool) («afterDefault» : Bool)
  | makeAvailableCA2856 («byAug10» : Bool) («secured» : Bool) («delinquentIfPrepared» : Bool) («auditAccess» : Bool)
  deriving Repr, ToJson, FromJson

def recordedPropertyCollectionPlan : RecordedPropertyCollectionQuestion → Plan Finding
  | .coinsCA2502 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.coins.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2502",[[qualified d (a0) a1 rfl]]⟩
  | .eftCA2503_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.eft.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2503.1",[[predicate d]]⟩
  | .specialFundsCA2503 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.specialFunds.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2503",[[implication d a0 (a1) rfl]]⟩
  | .bankDepositCA2507 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := BillPayment.bankDeposit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2507",[[predicate d]]⟩
  | .refundBankCA2508 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := BillPayment.refundBank.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2508",[alternative d (a0 && a1) (a2) (0) rfl]⟩
  | .warrantOrderCA2511 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision Bool := BillPayment.warrantOrder.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"2511",[[predicate d]]⟩
  | .notePenaltyCA2516 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Date × Nat)) := BillPayment.notePenalty.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2516",[[optional d]]⟩
  | .collectAllCA2602 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := BillPayment.collectAll.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2602",[[optional d]]⟩
  | .initialChargeCA2603 a0 a1 =>
    let d : SourceReading.Decision Nat := BillPayment.initialCharge.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2603",[[computed d]]⟩
  | .subsequentChargeCA2604 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := BillPayment.subsequentCharge.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2604",[alternative d (a0) (a2+a1) (a2) rfl]⟩
  | .publicationCA2610 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.publication.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2610",[[predicate d]]⟩
  | .thirdPartyBillCA2610_6 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.thirdPartyBill.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2610.6",[[implication d a0 (a1) rfl]]⟩
  | .dischargeFilingCA2611_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.dischargeFiling.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2611.1",[[predicate d]]⟩
  | .orderAmountCA2611_3 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := BillPayment.orderAmount.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2611.3",[alternative d (a0) (a1-a2) (a1) rfl]⟩
  | .markDefaultCA2612 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.markDefault.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2612",[[implication d a0 (a1) rfl]]⟩
  | .substituteCA2612_6 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.substitute.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2612.6",[[predicate d]]⟩
  | .placeCA2613 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.place.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2613",[[predicate d]]⟩
  | .entryOnRollCA2614 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.entryOnRoll.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2614",[[predicate d]]⟩
  | .listsCA2614_5 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.lists.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2614.5",[[predicate d]]⟩
  | .ineligibilityNoticeCA2615_5 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision (Bool × Bool) := BillPayment.ineligibilityNotice.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"2615.5",[[computed d]]⟩
  | .defaultDetailsCA2624 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.defaultDetails.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2624",[[implication d a0 (a1) rfl]]⟩
  | .auditorReportCA2628 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := BillPayment.auditorReport.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2628",[[predicate d]]⟩
  | .oathCA2629 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.oath.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2629",[[predicate d]]⟩
  | .creditAtFinalCA2630 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := BillPayment.creditAtFinal.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2630",[[optional d]]⟩
  | .personalExposureCA2632 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := BillPayment.personalExposure.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2632",[[optional d]]⟩
  | .officeSuitCA2633 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := BillPayment.officeSuit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2633",[[computed d]]⟩
  | .initialEvidenceCA2634 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.initialEvidence.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2634",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .delinquentRollCA2707 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.delinquentRoll.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2707",[[implication d a0 ((a1 && a2)) rfl]]⟩
  | .retentionBurdenCA2780 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.retentionBurden.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2780",[[predicate d]]⟩
  | .identityCA2780_5 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := BillPayment.identity.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2780.5",[[predicate d]]⟩
  | .wrongStubCA2783 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.wrongStub.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2783",[[predicate d]]⟩
  | .remainderCA2812 a0 a1 =>
    let d : SourceReading.Decision Nat := BillPayment.remainder.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2812",[[computed d]]⟩
  | .auditPartCA2824 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.auditPart.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2824",[[predicate d]]⟩
  | .eliminateCA2851 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BillPayment.eliminate.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2851",[[predicate d]]⟩
  | .bookCA2853 a0 a1 =>
    let d : SourceReading.Decision String := BillPayment.book.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2853",[[computed d]]⟩
  | .makeAvailableCA2856 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := BillPayment.makeAvailable.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2856",[[predicate d]]⟩

def recordedPropertyCollectionRule := readPlan recordedPropertyCollectionPlan
theorem recordedPropertyCollection_cases (k : String) (x : RecordedPropertyCollectionQuestion) (v : Judgments Finding) :
    resolve (recordedPropertyCollectionRule k) x = some v ↔ permits (recordedPropertyCollectionRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
