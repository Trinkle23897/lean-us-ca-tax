import TaxLaw.SingleRuleBinding
import TaxLaw.CountyAdvance
import TaxLaw.PropertyRefundInterest
import TaxLaw.SaleSurplus
import TaxLaw.TaxCertificates
import TaxLaw.TrustReceipts

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedProceedsQuestion where
  | penaltyAssignedCA4502 («assignedAndRelated» : Bool) («sectionNum» : String)
  | dateAttachedCA4503 («sectionNum» : String) («attaches» : Date)
  | remainsCA4504 («defaulted» : Bool) («securedAfter» : Bool)
  | earmarkCA4512 («elected» : Bool) («allowedPurpose» : Bool)
  | owedLimitCA4513 («otherwiseOwed» : Nat) («proposed» : Nat)
  | eligibleCA4521 («authorized» : Bool) («securedOrSupplement» : Bool) («dayDefault» : Date) («offered» : Date)
  | collectionsEntryCA4522 («collected» : Nat) («assigned» : Nat)
  | endCollectionCA4525 («collectorCancels» : Bool) («owes» : Nat)
  | listCertificateCA4529 («saleDate» : Bool) («property» : Bool) («purchaserOrSuccessor» : Bool) («purchasePrice» : Bool) («paidToHolderAndApplication» : Bool)
  | transferCA4530 («canceled» : Bool) («paper» : Bool) («endorsed» : Bool) («electronicallyTransferred» : Bool)
  | statePortionCA4651_2 («amount» : Nat) («override» : Bool)
  | accountsCA4651_4 («treasurerAndAuditorAccurate» : Bool) («detailedVerifiedToControllerAtSettlement» : Bool)
  | currentCA4653 («securedCurrentTaxOrAssessment» : Bool) («usLieu» : Bool)
  | federalLieuCA4653_2 («usExempt» : Bool) («city» : Bool) («contraryAgency» : Bool)
  | delinquentListCostCA4653_8 («charge» : Nat)
  | currentMovableCA4655 («onCurrentUnsecured» : Bool) («taxOrAssessment» : Bool)
  | movablePenaltyCA4655_4 («penalty» : Nat) («stateJudgmentInterest» : Nat)
  | priorAssessmentCA4656_1 («chargedOrWouldSecured» : Bool) («adValorem» : Bool)
  | priorTaxCA4656 («chargedOrWouldSecured» : Bool) («adValorem» : Bool)
  | holdPlanCA4656_6 («planDeposits» : Nat) («distributedNow» : Nat)
  | distributionOnTerminationCA4656_7 («terminated» : Bool) («defaultedPlans» : Nat) («previouslyDistributed» : Nat)
  | delinquentMovableCA4658 («taxOrAssessment» : Bool) («onUnsecuredOrAbstract» : Bool)
  | lateMovablePenaltyCA4658_4 («penalty» : Nat) («stateJudgmentInterest» : Nat)
  | trustTaxCA4671 («includedThen» : Bool) («adValorem» : Bool)
  | trustAssessmentCA4671_3 («includedThen» : Bool) («otherThanTax» : Bool)
  | notifyCostCA4672_2 («afterStateAndCounty» : Nat) («actual» : Nat)
  | releasedCA4674 («timeExpired» : Bool) («unclaimed» : Nat) («unrecoveredAllowed» : Nat)
  | stopAgencyCA4702_7 («procedure» : Bool) («hearing» : Bool) («resolution» : Bool) («overdue» : Nat) («agencyTotal» : Nat)
  | orangeReserveCA4703_3 («orange» : Bool) («gov262205JPA» : Bool) («boardElected» : Bool) («bondsWithinAgreement» : Bool)
  | stillExtendCA4704 («adopted» : Bool) («defaulted» : Bool)
  | firstSecondCA4706 («receivable» : Nat) («firstPenalty» : Nat) («secondPenalty» : Nat) («secondCosts» : Nat)
  | advanceAssessmentCA4713_5 («bothElections» : Bool) («approved» : Bool) («assmnt» : Nat)
  | limitsOnWithdrawalCA4714 («notTreasury» : Bool) («levyAndCollect» : Bool) («proportional» : Nat)
  | depositoryCA4715 («legalDepositary» : Bool) («districtAndCountyProperResolution» : Bool)
  | floorMandatoryCA4716 («ordinary» : Nat) («constitutional» : Nat)
  | retroactivityCA5096_5 («constitutionalRetro» : Bool) («enacted» : Date) («thisSection» : Date)
  deriving Repr, ToJson, FromJson

def recordedProceedsPlan : RecordedProceedsQuestion → Plan Finding
  | .penaltyAssignedCA4502 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.penaltyAssigned.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4502",[[predicate d]]⟩
  | .dateAttachedCA4503 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := SaleProceeds.dateAttached.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4503",[[optional d]]⟩
  | .remainsCA4504 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.remains.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4504",[[predicate d]]⟩
  | .earmarkCA4512 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := SaleProceeds.earmark.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4512",[[computed d]]⟩
  | .owedLimitCA4513 a0 a1 =>
    let d : SourceReading.Decision Nat := SaleProceeds.owedLimit.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4513",[[computed d]]⟩
  | .eligibleCA4521 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := SaleProceeds.eligible.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4521",[[predicate d]]⟩
  | .collectionsEntryCA4522 a0 a1 =>
    let d : SourceReading.Decision (Nat × Nat × Bool) := SaleProceeds.collectionsEntry.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4522",[[computed d]]⟩
  | .endCollectionCA4525 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := SaleProceeds.endCollection.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4525",[[optional d]]⟩
  | .listCertificateCA4529 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := SaleProceeds.listCertificate.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"4529",[[predicate d]]⟩
  | .transferCA4530 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := SaleProceeds.transfer.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4530",[[predicate d]]⟩
  | .statePortionCA4651_2 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := SaleProceeds.statePortion.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4651.2",[[optional d]]⟩
  | .accountsCA4651_4 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.accounts.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4651.4",[[predicate d]]⟩
  | .currentCA4653 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.current.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4653",[[predicate d]]⟩
  | .federalLieuCA4653_2 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := SaleProceeds.federalLieu.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4653.2",[[computed d]]⟩
  | .delinquentListCostCA4653_8 a0 =>
    let d : SourceReading.Decision (String × Nat) := SaleProceeds.delinquentListCost.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"4653.8",[[computed d]]⟩
  | .currentMovableCA4655 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.currentMovable.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4655",[[predicate d]]⟩
  | .movablePenaltyCA4655_4 a0 a1 =>
    let d : SourceReading.Decision (String × Nat) := SaleProceeds.movablePenalty.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4655.4",[[computed d]]⟩
  | .priorAssessmentCA4656_1 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.priorAssessment.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4656.1",[[qualified d (a0) a1 rfl]]⟩
  | .priorTaxCA4656 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.priorTax.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4656",[[predicate d]]⟩
  | .holdPlanCA4656_6 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := SaleProceeds.holdPlan.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4656.6",[[optional d]]⟩
  | .distributionOnTerminationCA4656_7 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := SaleProceeds.distributionOnTermination.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4656.7",[alternative d (a0) (a1-a2) (0) rfl]⟩
  | .delinquentMovableCA4658 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.delinquentMovable.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4658",[[predicate d]]⟩
  | .lateMovablePenaltyCA4658_4 a0 a1 =>
    let d : SourceReading.Decision (String × Nat) := SaleProceeds.lateMovablePenalty.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4658.4",[[computed d]]⟩
  | .trustTaxCA4671 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.trustTax.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4671",[[predicate d]]⟩
  | .trustAssessmentCA4671_3 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.trustAssessment.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4671.3",[[predicate d]]⟩
  | .notifyCostCA4672_2 a0 a1 =>
    let d : SourceReading.Decision Nat := SaleProceeds.notifyCost.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4672.2",[[computed d]]⟩
  | .releasedCA4674 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := SaleProceeds.released.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4674",[[optional d]]⟩
  | .stopAgencyCA4702_7 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := SaleProceeds.stopAgency.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"4702.7",[[predicate d]]⟩
  | .orangeReserveCA4703_3 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := SaleProceeds.orangeReserve.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4703.3",[[computed d]]⟩
  | .stillExtendCA4704 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.stillExtend.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4704",[[predicate d]]⟩
  | .firstSecondCA4706 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := SaleProceeds.firstSecond.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4706",[[computed d]]⟩
  | .advanceAssessmentCA4713_5 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := SaleProceeds.advanceAssessment.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4713.5",[[optional d]]⟩
  | .limitsOnWithdrawalCA4714 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := SaleProceeds.limitsOnWithdrawal.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4714",[[optional d]]⟩
  | .depositoryCA4715 a0 a1 =>
    let d : SourceReading.Decision Bool := SaleProceeds.depository.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4715",[[predicate d]]⟩
  | .floorMandatoryCA4716 a0 a1 =>
    let d : SourceReading.Decision Nat := SaleProceeds.floorMandatory.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4716",[[computed d]]⟩
  | .retroactivityCA5096_5 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Date) := ParcelRefund.retroactivity.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5096.5",[[optional d]]⟩

def recordedProceedsRule := readPlan recordedProceedsPlan
theorem recordedProceeds_cases (k : String) (x : RecordedProceedsQuestion) (v : Judgments Finding) :
    resolve (recordedProceedsRule k) x = some v ↔ permits (recordedProceedsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
