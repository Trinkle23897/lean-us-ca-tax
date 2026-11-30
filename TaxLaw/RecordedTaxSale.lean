import TaxLaw.SingleRuleBinding
import TaxLaw.AuctionOffer
import TaxLaw.GoingIntoDefault
import TaxLaw.OwnerAtAuction
import TaxLaw.SaleAgreement
import TaxLaw.SaleLien
import TaxLaw.SalePower
import TaxLaw.SaleSteps

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedTaxSaleQuestion where
  | postingsCA3353 («newspaper» : Bool) («adRate» : Nat)
  | publicationContractCA3383 («properPortion» : Bool) («requiredRelatedItems» : Bool)
  | mayOrderCA3384 («ordered» : Bool)
  | incorrectCA3438 («discoveredBeforeNotToDefault» : Bool)
  | enterRollCA3439 («delinquentRoll» : Bool) («date» : Date) («amount» : Nat)
  | giveListCA3442 («date» : Date)
  | notifyAssessorCA3443 («declarationDate» : Date)
  | alternativeCA3443_5 («machinePrepared» : Bool)
  | originalVoidCA3444 («canceledOrVoid» : Bool) («original» : Nat) («otherwiseValidYears» : List Nat)
  | formPaymentCA3451 («authorized2502or25032or2504» : Bool) («collectorAccepts» : Bool)
  | dishonorCA3455 («notPaidOnPresentation» : Bool)
  | descriptionByCA3691_3 («year» : Nat)
  | creditSaleCA3693_1 («deferred» : Bool) («depositRequired» : Bool) («price» : Nat) («dueDays» : Nat) («consummated» : Bool)
  | necessaryCA3694 («approved» : Bool)
  | removeParcelCA3698_8 («counselRecommends» : Bool) («bestInterest» : Bool)
  | lateResolutionCA3699 («action» : Date) («approved» : Bool)
  | copyPublicationCA3700 («allConsents» : Bool) («agencyCopiesDelivered» : Date) («first» : Date) («timelyNonprofitRequest» : Bool)
  | stateCopyCA3700_5 («sent» : Date) («sale» : Date) («timePlace» : Bool) («postponementsNotified» : Bool)
  | publicBidderCA3705 («cityOrState» : Bool) («taxingOrRevenue» : Bool)
  | deliveredCA3708_1 («executed» : Bool) («recorded» : Bool)
  | executeCA3708 («fullPrice» : Bool)
  | clericalCA3708_5 («clericalOrFactual» : Bool) («statesReasons» : Bool)
  | conclusiveCA3711 («acknowledgedOrProved» : Bool) («actualFraud» : Bool)
  | rankOfDeedsCA3713 («coveredAgencyAndFinalDeed» : Bool) («bothRealtyInCA» : Bool)
  | trustCA3719 («receipts» : Nat) («ad» : Nat) («recording» : Nat)
  | claimBasisCA3721 («eligibleNotRevenue» : Bool) («precedingTaxOrAssessment» : Bool) («detailsUnpaidAndRates» : Bool)
  | stayShareCA3723 («disputed» : Bool) («settled» : Bool) («inTrust» : Nat)
  | defendCA3726 («deed» : Date) («refusal» : Option Date)
  | quietBuyerCA3727 («purchasedAtTaxSale» : Bool) («buyerOrClaimingThrough» : Bool)
  | agreementTaxCA3771 («tax» : Bool) («assessment» : Bool)
  | trusteeCA3772 («treasurerActingAsTrustee» : Bool) («consent» : Bool)
  | equivalentCA3773 («power» : Bool) («cityAgencyOrDistrictCountyCollects» : Bool)
  | statePriceCA3775 («stateOrCounty» : Bool) («jointBoardControllerAndAnyCity» : Bool) («paymentCollector» : Bool)
  | noSaleCA3776 («activeCertificate» : Bool) («buyerTaxingAgency» : Bool) («depositedFund» : Nat) («required4527» : Nat)
  | priorAgencyCA3791 («shorter» : Bool) («declared» : Date) («sale» : Date) («soldTwoYearsOrDeededToNonstateAgency» : Bool) («partlySold» : Bool) («rightSurvives» : Bool)
  | otherPublicCA3791_3 («shorter» : Bool) («declared» : Date) («sale» : Date) («stateCountyOrCollectedDistrict» : Bool) («redevelopmentInSurvey» : Bool)
  deriving Repr, ToJson, FromJson

def recordedTaxSalePlan : RecordedTaxSaleQuestion → Plan Finding
  | .postingsCA3353 a0 a1 =>
    let d : SourceReading.Decision (String × Nat) := DefaultSale.postings.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3353",[[computed d]]⟩
  | .publicationContractCA3383 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.publicationContract.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3383",[[predicate d]]⟩
  | .mayOrderCA3384 a0 =>
    let d : SourceReading.Decision (Bool × Bool × Bool) := DefaultSale.mayOrder.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3384",[[computed d]]⟩
  | .incorrectCA3438 a0 =>
    let d : SourceReading.Decision (Bool × Bool) := DefaultSale.incorrect.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3438",[[computed d]]⟩
  | .enterRollCA3439 a0 a1 a2 =>
    let d : SourceReading.Decision (String × String × Date × Nat) := DefaultSale.enterRoll.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3439",[[computed d]]⟩
  | .giveListCA3442 a0 =>
    let d : SourceReading.Decision Date := DefaultSale.giveList.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3442",[[computed d]]⟩
  | .notifyAssessorCA3443 a0 =>
    let d : SourceReading.Decision (String × Date) := DefaultSale.notifyAssessor.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3443",[[computed d]]⟩
  | .alternativeCA3443_5 a0 =>
    let d : SourceReading.Decision (Option String) := DefaultSale.alternative.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3443.5",[[optional d]]⟩
  | .originalVoidCA3444 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := DefaultSale.originalVoid.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3444",[[optional d]]⟩
  | .formPaymentCA3451 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.formPayment.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3451",[[predicate d]]⟩
  | .dishonorCA3455 a0 =>
    let d : SourceReading.Decision (Bool × Bool × Bool) := DefaultSale.dishonor.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3455",[[computed d]]⟩
  | .descriptionByCA3691_3 a0 =>
    let d : SourceReading.Decision Date := DefaultSale.descriptionBy.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3691.3",[[computed d]]⟩
  | .creditSaleCA3693_1 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Nat × Bool × Nat) := DefaultSale.creditSale.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"3693.1",[[computed d]]⟩
  | .necessaryCA3694 a0 =>
    let d : SourceReading.Decision Bool := DefaultSale.necessary.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3694",[[predicate d]]⟩
  | .removeParcelCA3698_8 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.removeParcel.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3698.8",[[predicate d]]⟩
  | .lateResolutionCA3699 a0 a1 =>
    let d : SourceReading.Decision (Date × Bool) := DefaultSale.lateResolution.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3699",[[computed d]]⟩
  | .copyPublicationCA3700 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := DefaultSale.copyPublication.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"3700",[[computed d]]⟩
  | .stateCopyCA3700_5 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := DefaultSale.stateCopy.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"3700.5",[[predicate d]]⟩
  | .publicBidderCA3705 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.publicBidder.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3705",[[predicate d]]⟩
  | .deliveredCA3708_1 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := DefaultSale.delivered.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3708.1",[[computed d]]⟩
  | .executeCA3708 a0 =>
    let d : SourceReading.Decision (Option Nat) := DefaultSale.execute.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"3708",[[optional d]]⟩
  | .clericalCA3708_5 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := DefaultSale.clerical.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3708.5",[[optional d]]⟩
  | .conclusiveCA3711 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.conclusive.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3711",[[qualified d (a0) a1 rfl]]⟩
  | .rankOfDeedsCA3713 a0 a1 =>
    let d : SourceReading.Decision (Option String) := DefaultSale.rankOfDeeds.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3713",[[optional d]]⟩
  | .trustCA3719 a0 a1 a2 =>
    let d : SourceReading.Decision (Nat × Nat) := DefaultSale.trust.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3719",[[computed d]]⟩
  | .claimBasisCA3721 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := DefaultSale.claimBasis.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3721",[[predicate d]]⟩
  | .stayShareCA3723 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := DefaultSale.stayShare.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3723",[alternative d (a0 && !a1) (a2) (0) rfl]⟩
  | .defendCA3726 a0 a1 =>
    let d : SourceReading.Decision Date := DefaultSale.defend.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3726",[[computed d]]⟩
  | .quietBuyerCA3727 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.quietBuyer.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3727",[[predicate d]]⟩
  | .agreementTaxCA3771 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.agreementTax.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3771",[[predicate d]]⟩
  | .trusteeCA3772 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := DefaultSale.trustee.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3772",[[computed d]]⟩
  | .equivalentCA3773 a0 a1 =>
    let d : SourceReading.Decision Bool := DefaultSale.equivalent.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3773",[[predicate d]]⟩
  | .statePriceCA3775 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := DefaultSale.statePrice.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3775",[[implication d a0 ((a1 && a2)) rfl]]⟩
  | .noSaleCA3776 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := DefaultSale.noSale.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"3776",[[predicate d]]⟩
  | .priorAgencyCA3791 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision (Bool × Bool) := DefaultSale.priorAgency.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"3791",[[computed d]]⟩
  | .otherPublicCA3791_3 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := DefaultSale.otherPublic.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"3791.3",[[predicate d]]⟩

def recordedTaxSaleRule := readPlan recordedTaxSalePlan
theorem recordedTaxSale_cases (k : String) (x : RecordedTaxSaleQuestion) (v : Judgments Finding) :
    resolve (recordedTaxSaleRule k) x = some v ↔ permits (recordedTaxSaleRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
