import TaxLaw.SingleRuleBinding
import TaxLaw.BeverageLiability
import TaxLaw.BeverageSurtax
import TaxLaw.BondObligations
import TaxLaw.BondWithdrawals
import TaxLaw.BreweryTransfer
import TaxLaw.DrawbackClaims
import TaxLaw.ExciseSanctions
import TaxLaw.ForfeitureClaims
import TaxLaw.HealthFundShares
import TaxLaw.IndustryFees
import TaxLaw.NicotineSale
import TaxLaw.TobaccoAssessment
import TaxLaw.TradeViolations

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedStampedFrom30442Question where
  | actionCA30442 («seized30436» : Bool) («beforeDisposal» : Bool) («seizureCounty» : String)
  | serveCA30443 («known» : Bool) («found» : Bool) («personalRegisteredOrCertified» : Bool) («onePublication30437» : Bool)
  | answerCA30444 («service» : Date)
  | defaultCA30445 («answerOnFile» : Bool) («answerPeriodEnd» : Date) («satisfiedByEvidence» : Bool)
  | hearingCA30446 («timelyAnswer» : Bool) («deadline» : Date)
  | standingCA30447 («timelyAnswer» : Bool) («evidenceOfErroneousOrIllegalSeizure» : Bool) («atHearing» : Bool)
  | recordsCA30453 («distributor» : Bool) («caDealerCarrierOrStorage» : Bool) («prescribedFormAndPeriodMet» : Bool)
  | reportCA30471 («requiredDataFailureRefusalInspectionOrFalseReport» : Bool) («count» : Nat)
  | fraudulentCA30472 («obligor» : Bool) («falseOrFraudulent» : Bool) («intent» : Bool)
  | machineCA30476 («controlOrAccess» : Bool) («knowingOrWillful» : Bool) («unmarkedForSale» : Bool)
  | generalCA30477 («violates» : Bool) («otherwiseProvided» : Bool)
  | purchasesCA30478 («retailer6015» : Bool) («knowinglyResale» : Bool) («licensedDistributorOrWholesaler» : Bool)
  | revokeSalesPermitsCA30479 («retailer» : Bool) («priorUnderPartWithinTen» : Bool) («currentConviction» : Date)
  | limitationCA30481 («offense» : Date)
  | holdUS5311 («officerReasonToBelieveUnpaidOrUnlawfulRemoval» : Bool) («forfeitureUndecided» : Bool) («elapsedHours» : Nat) («processOrIntervention» : Bool)
  | brewerUseUS5411 («authorizedPurpose» : Bool) («approvedNonjeopardizingAlternative» : Bool) («regulationsMet» : Bool)
  | markRequirementUS5412 («forConsumptionOrSale» : Bool) («transfer5414» : Bool) («excepted5222» : Bool)
  | bulkBeerUS5418 («authorizedBulkTransfer» : Bool) («released» : Date)
  | dealerLabelUS5675 («intentionalViolation» : Bool) («ownerOrAuthorizedAgent» : Bool) («containers» : Nat)
  | individualDutyUS5690 («identifiedOfficerEmployeeOrPartner» : Bool) («dutyToPerform» : Bool)
  | drawbackUS5706 («shippedFromUS» : Bool) («rulesAndProofSatisfied» : Bool) («taxPaidOnGoods» : Nat)
  | localRightsUS5734 («occupationalTaxPaid» : Bool)
  | markFraudUS5752 («proscribedInterference» : Bool) («intentDefraud» : Bool)
  | domesticSaleBarUS5753 («forfeitedCondemnedOrAbandoned» : Bool) («expectedPrice» : Nat) («dueTax» : Nat) («saleExpenses» : Nat)
  | hopeTitleCA31000 («withinArticle» : Bool)
  | wineRegulationUS5045 («penaltyQuestion» : Bool)
  | registerDealerUS5124 («subject5121Or5122» : Bool) («isFirm» : Bool)
  | registrationInfoUS5172 («applicantAndInterests» : Bool) («listedOperationsAndPremises» : Bool) («allRegulatoryInformation» : Bool)
  | dealerReferralUS5182 («retail» : Bool)
  | termsCA32002 («requiresOtherContext» : Bool)
  | definedTaxCA32004 («chapterNo» : Nat)
  | passingThroughCA32051 («continuousTransit» : Bool) («carrierCustody» : Bool) («refusesRequiredCheckOrAffidavit» : Bool)
  deriving Repr, ToJson, FromJson

def recordedStampedFrom30442Plan : RecordedStampedFrom30442Question → Plan Finding
  | .actionCA30442 a0 a1 a2 =>
    let d : SourceReading.Decision (Option String) := Stamped.action_30442.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30442",[[optional d]]⟩
  | .serveCA30443 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Stamped.serve_30443.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30443",[[predicate d]]⟩
  | .answerCA30444 a0 =>
    let d : SourceReading.Decision Date := Stamped.answer_30444.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"30444",[[computed d]]⟩
  | .defaultCA30445 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Date × Bool)) := Stamped.default_30445.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30445",[[optional d]]⟩
  | .hearingCA30446 a0 a1 =>
    let d : SourceReading.Decision (Option (Date × Bool)) := Stamped.hearing_30446.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30446",[[optional d]]⟩
  | .standingCA30447 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.standing_30447.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30447",[[predicate d]]⟩
  | .recordsCA30453 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.records_30453.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30453",[[predicate d]]⟩
  | .reportCA30471 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := Stamped.report_30471.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30471",[[optional d]]⟩
  | .fraudulentCA30472 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat)) := Stamped.fraudulent_30472.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30472",[[optional d]]⟩
  | .machineCA30476 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := Stamped.machine_30476.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30476",[[optional d]]⟩
  | .generalCA30477 a0 a1 =>
    let d : SourceReading.Decision Bool := Stamped.general_30477.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30477",[[qualified d (a0) a1 rfl]]⟩
  | .purchasesCA30478 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.purchases_30478.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30478",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .revokeSalesPermitsCA30479 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Date) := Stamped.revokeSalesPermits_30479.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30479",[[optional d]]⟩
  | .limitationCA30481 a0 =>
    let d : SourceReading.Decision Date := Stamped.limitation_30481.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"30481",[[computed d]]⟩
  | .holdUS5311 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := AlcoholLaw.hold.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"US:5311",[[predicate d]]⟩
  | .brewerUseUS5411 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := AlcoholLaw.brewerUse.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:5411",[[predicate d]]⟩
  | .markRequirementUS5412 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := AlcoholLaw.markRequirement.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:5412",[[qualified d (a0 && !a1) a2 rfl]]⟩
  | .bulkBeerUS5418 a0 a1 =>
    let d : SourceReading.Decision (String × Date) := AlcoholLaw.bulkBeer.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:5418",[[computed d]]⟩
  | .dealerLabelUS5675 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := AlcoholLaw.dealerLabel.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:5675",[[computed d]]⟩
  | .individualDutyUS5690 a0 a1 =>
    let d : SourceReading.Decision Bool := AlcoholLaw.individualDuty.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:5690",[[predicate d]]⟩
  | .drawbackUS5706 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := TobaccoLaw.drawback.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:5706",[[computed d]]⟩
  | .localRightsUS5734 a0 =>
    let d : SourceReading.Decision String := TobaccoLaw.localRights.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:5734",[[computed d]]⟩
  | .markFraudUS5752 a0 a1 =>
    let d : SourceReading.Decision Bool := TobaccoLaw.markFraud.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:5752",[[predicate d]]⟩
  | .domesticSaleBarUS5753 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := TobaccoLaw.domesticSaleBar.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"US:5753",[[predicate d]]⟩
  | .hopeTitleCA31000 a0 =>
    let d : SourceReading.Decision (Option String) := TobaccoLaw.hopeTitle.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"31000",[[optional d]]⟩
  | .wineRegulationUS5045 a0 =>
    let d : SourceReading.Decision String := DrinkTaxes.wineRegulation.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:5045",[[computed d]]⟩
  | .registerDealerUS5124 a0 a1 =>
    let d : SourceReading.Decision (String × Bool) := DrinkTaxes.registerDealer.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:5124",[[computed d]]⟩
  | .registrationInfoUS5172 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := DrinkTaxes.registrationInfo.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:5172",[[predicate d]]⟩
  | .dealerReferralUS5182 a0 =>
    let d : SourceReading.Decision Nat := DrinkTaxes.dealerReferral.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:5182",[alternative d (a0) (5122) (5121) rfl]⟩
  | .termsCA32002 a0 =>
    let d : SourceReading.Decision String := DrinkTaxes.terms.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"32002",[[computed d]]⟩
  | .definedTaxCA32004 a0 =>
    let d : SourceReading.Decision String := DrinkTaxes.definedTax.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"32004",[[computed d]]⟩
  | .passingThroughCA32051 a0 a1 a2 =>
    let d : SourceReading.Decision (String × Bool) := DrinkTaxes.passingThrough.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"32051",[[computed d]]⟩

def recordedStampedFrom30442Rule := readPlan recordedStampedFrom30442Plan
theorem recordedStampedFrom30442_cases (k : String) (x : RecordedStampedFrom30442Question) (v : Judgments Finding) :
    resolve (recordedStampedFrom30442Rule k) x = some v ↔ permits (recordedStampedFrom30442Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
