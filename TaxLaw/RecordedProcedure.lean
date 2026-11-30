import TaxLaw.SingleRuleBinding
import TaxLaw.AccrualDays
import TaxLaw.CollectionNotice
import TaxLaw.DerivativeAssessment
import TaxLaw.DistrictAction
import TaxLaw.ErrantRefund
import TaxLaw.ExceptionalNotices
import TaxLaw.FiscalStamps
import TaxLaw.InRem
import TaxLaw.InterestAdjustments
import TaxLaw.MathCorrections
import TaxLaw.ReciprocalCredit
import TaxLaw.RecordedDebt
import TaxLaw.ReferredDebts
import TaxLaw.RevenueOffenses
import TaxLaw.TaxAdministration
import TaxLaw.VoluntaryDisclosure

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedProcedureQuestion where
  | authorityUS6202 («otherwiseSet» : Bool)
  | handlingUS6804 («overridingProvision» : Bool)
  | timeWithdrawnUS6864 («jeopardizedCarrybackPayment» : Bool)
  | restrainingUS6904 («thirdPartySuit» : Bool)
  | auditorDelayCA19105 («individualOrFiduciary» : Bool) («finalReview» : Date) («sent» : Date)
  | hardshipCA19112 («individualOrFiduciaryDemonstratesSoleExtremeDisabilityOrCatastropheCause» : Bool) («granted» : Bool) («tainted» : Bool)
  | auditedCA19193 («signed» : Bool)
  | federalTaxUS6301 («imposedByInternalRevenueLaw» : Bool)
  | foreignCurrencyUS6316 («withinRegulations» : Bool)
  | roundCreditOrDemandCA19256 («amountInCents» : Nat)
  | report2002CA19283 («dojReport» : Date)
  | trustPaymentCA19289 («n» : Nat)
  | calRegCA19290_1 («appropriateWithinArticle» : Bool)
  | additionalResourcesCA19290 («neededFor19286» : Bool)
  | installmentsUS6403 («extraInstallment» : Nat) («unpaidInstallments» : Nat) («paidTotal» : Nat) («correctTax» : Nat)
  | officerReviewUS6406 («fraud» : Bool) («mathMistake» : Bool) («taxCourtException» : Bool)
  | escheatUS6408 («stateEscheatOrDeathPropertyRuleApplies» : Bool)
  | informationUS6631 («noticeIndividualRequiredInterest» : Bool)
  | roundingUS7504 («regulationApplies» : Bool) («cents» : Nat)
  | postalExpenseUS7509 («costAttributableToChapter21» : Nat)
  | treasurySealUS7514 («approvedSubstituteSealOnCertificateOrAttestation» : Bool) («federalRegisterMaterial» : Bool)
  | courseUS7516 («eligibleGovernmentPersonnel» : Bool) («writtenRequest» : Bool) («trainingAndAidsCosts» : Nat)
  | priceLevyUS7261 («prohibitedRetailPriceRepresentation» : Bool)
  | taxStillDueUS7262 («subject4411DespiteNonpayment» : Bool) («due» : Nat)
  | taxableGoodsUS7268 («coveredCustodyAndFraudulentPurpose» : Bool) («tax» : Nat)
  | estateMaterialsUS7269 («failureEstateDutyOrProduction» : Bool)
  | fraudulentDrawbackUS7304 («wrongfulClaimFraudEstablished» : Nat) («flatChosen» : Bool)
  | seizureUS7321 («forfeitable» : Bool)
  | custodyUS7322 («authorityToSeize» : Bool)
  | customsReliefUS7327 («taxForfeiture» : Bool)
  | entryRefusalsUS7342 («coveredRefusalsOf7606» : Nat)
  | corporatePersonUS7343 («corporateOfficerOrEmployee» : Bool) («partnerOrEmployee» : Bool) («underRequiredDuty» : Bool)
  | revenueOfficerUS7344 («designatedOrActingInSuchCapacity» : Bool)
  | unpaidEstateUS7404 («unpaidAtDueDate» : Bool)
  | suitProceedsUS7406 («judgmentOrRecoveryForTaxCostForfeiturePenalty» : Nat)
  | preparerProofUS7427 («willfulUnderstatementIssue6694b» : Bool)
  deriving Repr, ToJson, FromJson

def recordedProcedurePlan : RecordedProcedureQuestion → Plan Finding
  | .authorityUS6202 a0 =>
    let d : SourceReading.Decision String := Disputes.authority.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6202",[[computed d]]⟩
  | .handlingUS6804 a0 =>
    let d : SourceReading.Decision String := Disputes.handling.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6804",[[computed d]]⟩
  | .timeWithdrawnUS6864 a0 =>
    let d : SourceReading.Decision String := Disputes.timeWithdrawn.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6864",[[computed d]]⟩
  | .restrainingUS6904 a0 =>
    let d : SourceReading.Decision String := Disputes.restraining.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6904",[[computed d]]⟩
  | .auditorDelayCA19105 a0 a1 a2 =>
    let d : SourceReading.Decision (Date × Date) := Disputes.auditorDelay.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"19105",[[computed d]]⟩
  | .hardshipCA19112 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := Disputes.hardship.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"19112",[[computed d]]⟩
  | .auditedCA19193 a0 =>
    let d : SourceReading.Decision String := Disputes.audited.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19193",[[computed d]]⟩
  | .federalTaxUS6301 a0 =>
    let d : SourceReading.Decision String := DueProcess.federalTax.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6301",[[computed d]]⟩
  | .foreignCurrencyUS6316 a0 =>
    let d : SourceReading.Decision String := DueProcess.foreignCurrency.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6316",[[computed d]]⟩
  | .roundCreditOrDemandCA19256 a0 =>
    let d : SourceReading.Decision Nat := DueProcess.roundCreditOrDemand.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19256",[[computed d]]⟩
  | .report2002CA19283 a0 =>
    let d : SourceReading.Decision Bool := DueProcess.report2002.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19283",[[predicate d]]⟩
  | .trustPaymentCA19289 a0 =>
    let d : SourceReading.Decision (Nat × String) := DueProcess.trustPayment.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19289",[[computed d]]⟩
  | .calRegCA19290_1 a0 =>
    let d : SourceReading.Decision String := DueProcess.calReg.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19290.1",[[computed d]]⟩
  | .additionalResourcesCA19290 a0 =>
    let d : SourceReading.Decision String := DueProcess.additionalResources.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19290",[[computed d]]⟩
  | .installmentsUS6403 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Nat) := ReleaseRefund.installments.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"US:6403",[[computed d]]⟩
  | .officerReviewUS6406 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ReleaseRefund.officerReview.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:6406",[[qualified d (!a0 && !a1) a2 rfl]]⟩
  | .escheatUS6408 a0 =>
    let d : SourceReading.Decision String := ReleaseRefund.escheat.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6408",[[computed d]]⟩
  | .informationUS6631 a0 =>
    let d : SourceReading.Decision String := Remedy.information.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:6631",[[computed d]]⟩
  | .roundingUS7504 a0 a1 =>
    let d : SourceReading.Decision Nat := Examination.rounding.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:7504",[[computed d]]⟩
  | .postalExpenseUS7509 a0 =>
    let d : SourceReading.Decision (String × Nat) := Examination.postalExpense.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7509",[[computed d]]⟩
  | .treasurySealUS7514 a0 a1 =>
    let d : SourceReading.Decision Bool := Examination.treasurySeal.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:7514",[[qualified d (a0) a1 rfl]]⟩
  | .courseUS7516 a0 a1 a2 =>
    let d : SourceReading.Decision (String × Nat) := Examination.course.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:7516",[[computed d]]⟩
  | .priceLevyUS7261 a0 =>
    let d : SourceReading.Decision Nat := Proceedings.priceLevy.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7261",[[computed d]]⟩
  | .taxStillDueUS7262 a0 a1 =>
    let d : SourceReading.Decision (Nat × Nat × Nat) := Proceedings.taxStillDue.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:7262",[[computed d]]⟩
  | .taxableGoodsUS7268 a0 a1 =>
    let d : SourceReading.Decision (String × Nat × Nat) := Proceedings.taxableGoods.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:7268",[[computed d]]⟩
  | .estateMaterialsUS7269 a0 =>
    let d : SourceReading.Decision (Nat × String) := Proceedings.estateMaterials.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7269",[[computed d]]⟩
  | .fraudulentDrawbackUS7304 a0 a1 =>
    let d : SourceReading.Decision Nat := Proceedings.fraudulentDrawback.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:7304",[[computed d]]⟩
  | .seizureUS7321 a0 =>
    let d : SourceReading.Decision String := Proceedings.seizure.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7321",[[computed d]]⟩
  | .custodyUS7322 a0 =>
    let d : SourceReading.Decision String := Proceedings.custody.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7322",[[computed d]]⟩
  | .customsReliefUS7327 a0 =>
    let d : SourceReading.Decision String := Proceedings.customsRelief.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7327",[[computed d]]⟩
  | .entryRefusalsUS7342 a0 =>
    let d : SourceReading.Decision Nat := Proceedings.entryRefusals.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7342",[[computed d]]⟩
  | .corporatePersonUS7343 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Proceedings.corporatePerson.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:7343",[[predicate d]]⟩
  | .revenueOfficerUS7344 a0 =>
    let d : SourceReading.Decision String := Proceedings.revenueOfficer.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7344",[[computed d]]⟩
  | .unpaidEstateUS7404 a0 =>
    let d : SourceReading.Decision String := Proceedings.unpaidEstate.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7404",[[computed d]]⟩
  | .suitProceedsUS7406 a0 =>
    let d : SourceReading.Decision (Nat × String) := Proceedings.suitProceeds.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7406",[[computed d]]⟩
  | .preparerProofUS7427 a0 =>
    let d : SourceReading.Decision String := Proceedings.preparerProof.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7427",[[computed d]]⟩

def recordedProcedureRule := readPlan recordedProcedurePlan
theorem recordedProcedure_cases (k : String) (x : RecordedProcedureQuestion) (v : Judgments Finding) :
    resolve (recordedProcedureRule k) x = some v ↔ permits (recordedProcedureRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
