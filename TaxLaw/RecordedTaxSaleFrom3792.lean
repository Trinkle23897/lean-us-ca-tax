import TaxLaw.SingleRuleBinding
import TaxLaw.AdverseTitle
import TaxLaw.RedemptionCost
import TaxLaw.RedemptionError
import TaxLaw.RedemptionPlan
import TaxLaw.SaleAgreement
import TaxLaw.SeparatedRedemption

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedTaxSaleFrom3792Question where
  | jointCA3792 («shorter» : Bool) («declared» : Date) («sale» : Date) («agencies» : Nat) («soldTwoYearsOrDeeded» : Bool)
  | maxOptionCA3794 («start» : Date)
  | controllerCA3795 («granted» : Bool)
  | publishAgreementCA3798 («paper» : Bool) («weeklyThree» : Bool) («threePosted» : Bool)
  | costToAgencyCA3800 («purchasingTaxAgencyOrNonprofit» : Bool) («cost» : Nat)
  | fixRequiredCA3804_2 («clericalOrFactError» : Bool)
  | trustFundCA3808 («lieu37915» : Bool) («payment» : Nat)
  | crossProceedCA3810 («execution» : Date) («commenced» : Date)
  | saleMarginCA3813 («sale» : Date)
  | coagencyCA3841 («deededForTaxesCount» : Nat) («sellerAndBuyerAmongThem» : Bool) («agreed» : Bool)
  | knownClaimantCA3951 («knownOrRecord» : Bool) («preDeed» : Bool) («special» : Bool) («determiningSpecial» : Bool) («sale» : Date)
  | unknownCA3952 («unknownAdversePrior» : Bool) («prescribedDesignation» : Bool) («decedentNamed» : Bool)
  | unknownOrdinaryCA3953 («unknownNonspecial» : Bool) («exact3953Form» : Bool)
  | specialLienNameCA3954 («unknownSpecial» : Bool) («recordedLienDescriptionInForm» : Bool)
  | necessaryPartiesCA3955 («unknownClaimants» : Bool) («payeeIfAny» : Bool) («recordOwnersOrClaimants» : Bool) («treasurer» : Bool)
  | pendenceCA3956 («filed» : Date) («recordedWhereSituated» : Date) («properContents» : Bool)
  | summonsContentsCA3957 («ccp41220» : Bool) («description» : Bool) («object» : Bool) («matchingDesignation» : Bool)
  | postingCA3958 («issued» : Date) («posted» : Date) («conspicuousOnProperty» : Bool)
  | knownServiceCA3959 («known» : Bool) («civilService» : Bool)
  | unknownServiceCA3960 («ccp41550» : Bool) («affidavitOfDiligenceIncludingHeirs» : Bool)
  | rightsByPublicationCA3961 («properService» : Bool) («finished» : Date)
  | proceedsToTreasurerCA3965 («saleOrPartitionOrdered» : Bool) («unknownSpecialShare» : Nat)
  | bindingCA3968 («finalDecree» : Bool) («coveredNamedUnknownOrHeirs» : Bool) («properlyServed» : Bool)
  | treasurerCA3971 («custodianCollectedFunds» : Bool) («cancelDuty» : Bool)
  | specificCA3972 («improvementActLien» : Bool) («specificRealParcel» : Bool)
  | stillRedeemCA4101 («defaulted» : Bool) («terminated» : Bool)
  | additionalCA4101_5 («inDefault» : Bool)
  | chargeCollectorCA4104_3 («settled2630» : Bool) («unpaidAll» : Nat)
  | receiptCA4106_1 («approvedProcedure» : Bool) («mail» : Bool) («requested» : Bool)
  | quietTitleCA4113 («redeemed» : Bool) («claimsThroughOrRedeemer» : Bool)
  | removeCreditCA4142 («whole» : Nat) («portion» : Nat) («wholeExFee» : Nat)
  | remainderRulesCA4159 («otherwiseSpecial» : Bool)
  | backTaxCA4187 («installmentsRequired» : Nat) («currentAndCharges» : Nat)
  | firstFifthCA4219 («due» : Nat) («paid» : Nat) («electionLate» : Bool) («beforeDelinquency» : Bool) («withFullCurrent» : Bool)
  | usualCA4226 («specialPlanProvision» : Bool)
  | allPlansCA4336 («gross» : Nat) («backIncludingInterest» : Nat)
  deriving Repr, ToJson, FromJson

def recordedTaxSaleFrom3792Plan : RecordedTaxSaleFrom3792Question → Plan Finding
  | .jointCA3792 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := DefaultSale.joint.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"3792",[[predicate d]]⟩
  | .maxOptionCA3794 a0 =>
    let d : SourceReading.Decision Date := DefaultSale.maxOption.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3794",[[computed d]]⟩
  | .controllerCA3795 a0 =>
    let d : SourceReading.Decision String := DefaultSale.controller.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3795",[[computed d]]⟩
  | .publishAgreementCA3798 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := DefaultSale.publishAgreement.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3798",[[predicate d]]⟩
  | .costToAgencyCA3800 a0 a1 =>
    let d : SourceReading.Decision Nat := DefaultSale.costToAgency.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3800",[alternative d (a0) (a1) (0) rfl]⟩
  | .fixRequiredCA3804_2 a0 =>
    let d : SourceReading.Decision (Option (Nat × Bool)) := DefaultSale.fixRequired.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3804.2",[[optional d]]⟩
  | .trustFundCA3808 a0 a1 =>
    let d : SourceReading.Decision (Nat × Nat) := DefaultSale.trustFund.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3808",[[computed d]]⟩
  | .crossProceedCA3810 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.crossProceed.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3810",[[predicate d]]⟩
  | .saleMarginCA3813 a0 =>
    let d : SourceReading.Decision (String × Date) := DefaultSale.saleMargin.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3813",[[computed d]]⟩
  | .coagencyCA3841 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := DefaultSale.coagency.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3841",[[predicate d]]⟩
  | .knownClaimantCA3951 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := DefaultSale.knownClaimant.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"3951",[[computed d]]⟩
  | .unknownCA3952 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := DefaultSale.unknown.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3952",[[computed d]]⟩
  | .unknownOrdinaryCA3953 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.unknownOrdinary.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3953",[[implication d a0 (a1) rfl]]⟩
  | .specialLienNameCA3954 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.specialLienName.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3954",[[implication d a0 (a1) rfl]]⟩
  | .necessaryPartiesCA3955 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := DefaultSale.necessaryParties.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"3955",[[implication d a0 ((a1 && a2 && a3)) rfl]]⟩
  | .pendenceCA3956 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := DefaultSale.pendence.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3956",[[predicate d]]⟩
  | .summonsContentsCA3957 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := DefaultSale.summonsContents.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"3957",[[predicate d]]⟩
  | .postingCA3958 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := DefaultSale.posting.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3958",[[predicate d]]⟩
  | .knownServiceCA3959 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.knownService.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3959",[[implication d a0 (a1) rfl]]⟩
  | .unknownServiceCA3960 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.unknownService.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3960",[[predicate d]]⟩
  | .rightsByPublicationCA3961 a0 a1 =>
    let d : SourceReading.Decision (Option (Date × String)) := DefaultSale.rightsByPublication.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3961",[[optional d]]⟩
  | .proceedsToTreasurerCA3965 a0 a1 =>
    let d : SourceReading.Decision (Option (String × Nat)) := DefaultSale.proceedsToTreasurer.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3965",[[optional d]]⟩
  | .bindingCA3968 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := DefaultSale.binding.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3968",[[predicate d]]⟩
  | .treasurerCA3971 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.treasurer.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3971",[[predicate d]]⟩
  | .specificCA3972 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.specific.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3972",[[predicate d]]⟩
  | .stillRedeemCA4101 a0 a1 =>
    let d : SourceReading.Decision Bool := OwnerRedemption.stillRedeem.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4101",[[qualified d (a0) a1 rfl]]⟩
  | .additionalCA4101_5 a0 =>
    let d : SourceReading.Decision (Bool × Bool) := OwnerRedemption.additional.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"4101.5",[[computed d]]⟩
  | .chargeCollectorCA4104_3 a0 a1 =>
    let d : SourceReading.Decision (Option (Bool × Nat)) := OwnerRedemption.chargeCollector.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4104.3",[[optional d]]⟩
  | .receiptCA4106_1 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Bool × Nat × Bool)) := OwnerRedemption.receipt.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4106.1",[[optional d]]⟩
  | .quietTitleCA4113 a0 a1 =>
    let d : SourceReading.Decision Bool := OwnerRedemption.quietTitle.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4113",[[predicate d]]⟩
  | .removeCreditCA4142 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := OwnerRedemption.removeCredit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4142",[[optional d]]⟩
  | .remainderRulesCA4159 a0 =>
    let d : SourceReading.Decision Bool := OwnerRedemption.remainderRules.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"4159",[[predicate d]]⟩
  | .backTaxCA4187 a0 a1 =>
    let d : SourceReading.Decision Nat := OwnerRedemption.backTax.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4187",[[computed d]]⟩
  | .firstFifthCA4219 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := OwnerRedemption.firstFifth.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"4219",[[predicate d]]⟩
  | .usualCA4226 a0 =>
    let d : SourceReading.Decision Bool := OwnerRedemption.usual.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"4226",[[predicate d]]⟩
  | .allPlansCA4336 a0 a1 =>
    let d : SourceReading.Decision Nat := OwnerRedemption.allPlans.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4336",[[computed d]]⟩

def recordedTaxSaleFrom3792Rule := readPlan recordedTaxSaleFrom3792Plan
theorem recordedTaxSaleFrom3792_cases (k : String) (x : RecordedTaxSaleFrom3792Question) (v : Judgments Finding) :
    resolve (recordedTaxSaleFrom3792Rule k) x = some v ↔ permits (recordedTaxSaleFrom3792Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
