import TaxLaw.SingleRuleBinding
import TaxLaw.AbstractEntries
import TaxLaw.AssessmentJudgment
import TaxLaw.CollectionAlternate
import TaxLaw.MovablesDue
import TaxLaw.UnsecuredRemedies

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedPropertyCollectionFrom2857Question where
  | securedOathCA2857 («administeredAndSubscribedSecured» : Bool) («paidCredited» : Bool)
  | footSecuredCA2858 («charges» : List Nat) («payments» : List Nat)
  | delayedCA2860 («days» : Nat) («totalCharged» : Nat)
  | noCreditCA2861 («actionCommenced» : Bool) («uncollected» : Nat) («otherwiseCredit» : Nat)
  | proofCA2862 («unpaidOnRoll» : Bool) («contradicted» : Bool)
  | dueCA2901 («unsecured» : Bool) («lien» : Date)
  | completeCA2902 («assessorWritten» : Bool) («asPrescribed» : Bool)
  | mustCollectCA2903 («unsecured» : Bool) («taxDue» : Nat)
  | ratesCA2905 («historicalEscape» : Bool) («currAdjusted» : Nat) («priorRate» : Nat) («historicalAssessed» : Nat) («historicalRate» : Nat)
  | transmitCA2909_1 («onOrAfterDue» : Bool) («practicable» : Bool) («writtenToCollector» : Bool)
  | onRequestCA2910_7 («authorized» : Bool) («paidInFull» : Bool) («writtenRequest» : Bool) («deliveryDays» : Nat)
  | transferAuthorityCA2921_5 («order» : Bool) («legalAdviserConsentsCanceled» : Bool) («transferredAmount» : Nat)
  | dischargeCA2923 («unsecuredDelinquency» : Bool) («officer» : Bool) («verified» : Bool) («compliesGov» : Bool)
  | formCA2927_1 («allEssential» : Bool) («auditor» : Bool) («supervisors» : Bool)
  | annualListCA2927_2 («annualDelinquency» : Bool) («unpaid» : List Nat) («inserted» : List Nat)
  | certifyCA2927_3 («newListOrAdd» : Bool) («auditorCertifiesTrueEssential» : Bool)
  | repairCA2927_4 («otherwiseCorrectableOnOriginal» : Bool) («sameManner» : Bool) («originalTimeLimit» : Bool)
  | proofCA2927_5 («properRollListOrCertifiedCopy» : Bool) («unpaid» : Bool) («unsecured» : Bool) («rebutted» : Bool)
  | partialReleaseCA2927_7 («recordedShareAndRequest» : Bool) («accepted» : Bool) («due» : Nat) («owned» : Nat) («total» : Nat) («paid» : Nat)
  | conclusiveCA2928_1 («disposedBy2928» : Bool) («onceDelinquent» : Bool) («listed» : Bool)
  | priorRollRetentionCA2928 («supervisorOrder» : Bool) («certifiedList» : Bool) («certifiedMedia» : Bool) («retentionFromOriginalYears» : Nat)
  | inventoryCA2952 («itemsSeizedAndSold» : List Nat) («recorded» : List Nat)
  | alternativeCA2953_1 («assessedUnsecured» : Bool) («commercialPublicNotice» : Bool) («publicAuctionAdvertised» : Bool) («previousYearSeizure» : Bool)
  | priorityCA2956 («writUnderArticle» : Bool) («partyRequests» : Bool)
  | saleNoticeCA2957 («newTimeAndPlace» : Bool) («days» : Nat) («published» : Bool) («publicLocations» : Nat)
  | priorRedemptionCA2959 («owner» : Bool) («bidAccepted» : Bool) («obligationsSatisfied» : Bool)
  | titleCA2960 («bidPaid» : Bool) («deliveredWithBill» : Bool)
  | excessCA2961 («bid» : Nat) («taxes» : Nat) («fees» : Nat) («penalties» : Nat) («unclaimedAfterThreeYears» : Bool)
  | leftoverCA2962 («unsold» : Bool) («leftAtSaleSite» : Bool)
  | outerDeadlineCA2963 («d» : Date) («tolledDays» : Nat)
  | movedCA3002 («newCounty» : Bool) («originalCollectorEmploysCounsel» : Bool)
  | civilCollectionCA3003 («delinquent» : Bool) («insufficientRealLien» : Bool) («liableParty» : Bool)
  | suitEvidenceCA3004 («rollOrCertified» : Bool) («taxpayerPropertyBalance» : Bool) («rebutted» : Bool)
  | serviceCostsCA3005 («judgment» : Nat) («properServiceCost» : Nat) («paidInFull» : Bool)
  | suitPeriodCA3007 («d» : Date) («prohibitedDays» : Nat)
  | amountCA3102 («filed» : Bool) («tax» : Nat) («penalty» : Nat) («interest» : Nat)
  deriving Repr, ToJson, FromJson

def recordedPropertyCollectionFrom2857Plan : RecordedPropertyCollectionFrom2857Question → Plan Finding
  | .securedOathCA2857 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.securedOath.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2857",[[predicate d]]⟩
  | .footSecuredCA2858 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := BillPayment.footSecured.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2858",[[optional d]]⟩
  | .delayedCA2860 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := BillPayment.delayed.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2860",[[optional d]]⟩
  | .noCreditCA2861 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := BillPayment.noCredit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2861",[[computed d]]⟩
  | .proofCA2862 a0 a1 =>
    let d : SourceReading.Decision Bool := BillPayment.proof.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2862",[[qualified d (a0) a1 rfl]]⟩
  | .dueCA2901 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := UnsecuredBooks.due.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2901",[[optional d]]⟩
  | .completeCA2902 a0 a1 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.complete.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2902",[[predicate d]]⟩
  | .mustCollectCA2903 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := UnsecuredBooks.mustCollect.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2903",[[optional d]]⟩
  | .ratesCA2905 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := UnsecuredBooks.rates.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"2905",[[computed d]]⟩
  | .transmitCA2909_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.transmit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2909.1",[[predicate d]]⟩
  | .onRequestCA2910_7 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.onRequest.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2910.7",[[predicate d]]⟩
  | .transferAuthorityCA2921_5 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × String)) := UnsecuredBooks.transferAuthority.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2921.5",[[optional d]]⟩
  | .dischargeCA2923 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.discharge.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2923",[[predicate d]]⟩
  | .formCA2927_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.form.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2927.1",[[predicate d]]⟩
  | .annualListCA2927_2 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.annualList.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2927.2",[[predicate d]]⟩
  | .certifyCA2927_3 a0 a1 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.certify.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2927.3",[[implication d a0 (a1) rfl]]⟩
  | .repairCA2927_4 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.repair.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2927.4",[[predicate d]]⟩
  | .proofCA2927_5 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.proof.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2927.5",[[qualified d (a0 && a1 && a2) a3 rfl]]⟩
  | .partialReleaseCA2927_7 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.partialRelease.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"2927.7",[[predicate d]]⟩
  | .conclusiveCA2928_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.conclusive.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2928.1",[[predicate d]]⟩
  | .priorRollRetentionCA2928 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.priorRollRetention.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2928",[[predicate d]]⟩
  | .inventoryCA2952 a0 a1 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.inventory.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2952",[[predicate d]]⟩
  | .alternativeCA2953_1 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.alternative.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2953.1",[[predicate d]]⟩
  | .priorityCA2956 a0 a1 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.priority.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2956",[[predicate d]]⟩
  | .saleNoticeCA2957 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.saleNotice.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2957",[[predicate d]]⟩
  | .priorRedemptionCA2959 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.priorRedemption.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2959",[[predicate d]]⟩
  | .titleCA2960 a0 a1 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.title.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2960",[[predicate d]]⟩
  | .excessCA2961 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Nat × Bool) := UnsecuredBooks.excess.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"2961",[[computed d]]⟩
  | .leftoverCA2962 a0 a1 =>
    let d : SourceReading.Decision (Option String) := UnsecuredBooks.leftover.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2962",[[optional d]]⟩
  | .outerDeadlineCA2963 a0 a1 =>
    let d : SourceReading.Decision Date := UnsecuredBooks.outerDeadline.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2963",[[computed d]]⟩
  | .movedCA3002 a0 a1 =>
    let d : SourceReading.Decision (Option String) := UnsecuredBooks.moved.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3002",[[optional d]]⟩
  | .civilCollectionCA3003 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.civilCollection.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3003",[[predicate d]]⟩
  | .suitEvidenceCA3004 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.suitEvidence.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3004",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .serviceCostsCA3005 a0 a1 a2 =>
    let d : SourceReading.Decision (Nat × Nat) := UnsecuredBooks.serviceCosts.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3005",[[computed d]]⟩
  | .suitPeriodCA3007 a0 a1 =>
    let d : SourceReading.Decision Date := UnsecuredBooks.suitPeriod.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3007",[[computed d]]⟩
  | .amountCA3102 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option Nat) := UnsecuredBooks.amount.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"3102",[[optional d]]⟩

def recordedPropertyCollectionFrom2857Rule := readPlan recordedPropertyCollectionFrom2857Plan
theorem recordedPropertyCollectionFrom2857_cases (k : String) (x : RecordedPropertyCollectionFrom2857Question) (v : Judgments Finding) :
    resolve (recordedPropertyCollectionFrom2857Rule k) x = some v ↔ permits (recordedPropertyCollectionFrom2857Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
