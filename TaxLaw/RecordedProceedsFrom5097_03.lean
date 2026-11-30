import TaxLaw.SingleRuleBinding
import TaxLaw.PropertyRefundInterest
import TaxLaw.PropertyRefundLimit
import TaxLaw.PropertyRefundSuit

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedProceedsFrom5097_03Question where
  | notImpoundedCA5097_03 («tax» : Nat) («disputed» : Nat)
  | veteranCorrectionCA5097_3 («correction2055» : Bool) («excess» : Nat) («paid» : Date) («returned» : Date)
  | mayIncludeCA5099 («county» : Nat) («otherCityDistrictCountyCollected» : Nat)
  | stateMoneyCA5100 («paidToState» : Nat)
  | fundSourceCA5101 («district» : Bool) («charterCity» : Bool)
  | moveToCountyCA5102 («allowedTimeExpired» : Bool) («withoutFiling» : Bool) («boardOrder» : Bool)
  | creditInsteadCA5103 («authorizedWrittenSettlement» : Bool) («tax» : Nat) («accrued» : Nat) («additionalInterestAgreed» : Nat) («applied» : Nat)
  | chargesBaseCA5106 («paidAfterDelinquency» : Bool) («taxReturned» : Nat)
  | includeChargesCA5107 («tax» : Nat) («penalty» : Nat) («interestDue» : Nat) («levyCosts» : Nat)
  | automaticVeteransCA5108 («recipientVeteranOrSurvivingSpouse» : Bool) («due2055» : Bool)
  | partOnlyCA5143 («sued» : List Nat) («challenged» : List Nat)
  | judgmentCA5144 («invalid» : Bool) («taxOnInvalidPart» : Nat)
  | precedenceCA5149 («non5148» : Bool) («otherSpecialPriority» : Bool)
  | lateBaseCA5149_5 («afterDelinquency» : Bool) («allowedTax» : Nat)
  | courtInterestCA5150_5 («covered830cRecovery» : Bool) («filed» : Date) («penaltyPaid» : Date) («judgment» : Date)
  | ancillaryFeesCA5152 («courtRecovery» : Bool) («specificViolation» : Bool) («assessorShouldUse538» : Bool) («reasonable» : Nat)
  | impoundedInterestCA5153 («impound269061aUsedToRefund» : Bool) («actualRateAccruals» : List Nat)
  | evidenceCA5170 («stateAssessmentRefund» : Bool) («valuationEvidence» : Bool)
  deriving Repr, ToJson, FromJson

def recordedProceedsFrom5097_03Plan : RecordedProceedsFrom5097_03Question → Plan Finding
  | .notImpoundedCA5097_03 a0 a1 =>
    let d : SourceReading.Decision Nat := ParcelRefund.notImpounded.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5097.03",[[computed d]]⟩
  | .veteranCorrectionCA5097_3 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option Nat) := ParcelRefund.veteranCorrection.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"5097.3",[[optional d]]⟩
  | .mayIncludeCA5099 a0 a1 =>
    let d : SourceReading.Decision Nat := ParcelRefund.mayInclude.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5099",[[computed d]]⟩
  | .stateMoneyCA5100 a0 =>
    let d : SourceReading.Decision (String × Nat) := ParcelRefund.stateMoney.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5100",[[computed d]]⟩
  | .fundSourceCA5101 a0 a1 =>
    let d : SourceReading.Decision String := ParcelRefund.fundSource.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5101",[[computed d]]⟩
  | .moveToCountyCA5102 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ParcelRefund.moveToCounty.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5102",[[predicate d]]⟩
  | .creditInsteadCA5103 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option Nat) := ParcelRefund.creditInstead.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"5103",[[optional d]]⟩
  | .chargesBaseCA5106 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := ParcelRefund.chargesBase.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5106",[[optional d]]⟩
  | .includeChargesCA5107 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := ParcelRefund.includeCharges.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"5107",[[computed d]]⟩
  | .automaticVeteransCA5108 a0 a1 =>
    let d : SourceReading.Decision Bool := ParcelRefund.automaticVeterans.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5108",[[predicate d]]⟩
  | .partOnlyCA5143 a0 a1 =>
    let d : SourceReading.Decision Bool := ParcelRefund.partOnly.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5143",[[predicate d]]⟩
  | .judgmentCA5144 a0 a1 =>
    let d : SourceReading.Decision Nat := ParcelRefund.judgment.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5144",[alternative d (a0) (a1) (0) rfl]⟩
  | .precedenceCA5149 a0 a1 =>
    let d : SourceReading.Decision Bool := ParcelRefund.precedence.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5149",[[qualified d (a0) a1 rfl]]⟩
  | .lateBaseCA5149_5 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := ParcelRefund.lateBase.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5149.5",[[optional d]]⟩
  | .courtInterestCA5150_5 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option (Date × Date)) := ParcelRefund.courtInterest.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"5150.5",[[optional d]]⟩
  | .ancillaryFeesCA5152 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option Nat) := ParcelRefund.ancillaryFees.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"5152",[[optional d]]⟩
  | .impoundedInterestCA5153 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := ParcelRefund.impoundedInterest.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5153",[[optional d]]⟩
  | .evidenceCA5170 a0 a1 =>
    let d : SourceReading.Decision Bool := ParcelRefund.evidence.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5170",[[predicate d]]⟩

def recordedProceedsFrom5097_03Rule := readPlan recordedProceedsFrom5097_03Plan
theorem recordedProceedsFrom5097_03_cases (k : String) (x : RecordedProceedsFrom5097_03Question) (v : Judgments Finding) :
    resolve (recordedProceedsFrom5097_03Rule k) x = some v ↔ permits (recordedProceedsFrom5097_03Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
