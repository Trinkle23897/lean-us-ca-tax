import TaxLaw.StatuteFormats
import TaxLaw.AdverseTitle
import TaxLaw.AuctionOffer
import TaxLaw.GoingIntoDefault
import TaxLaw.SaleAgreement
import TaxLaw.SaleLien
import TaxLaw.SalePower
import TaxLaw.SaleSteps
import TaxLaw.Secured

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactDefaultSaleInput where
  | readCA_3366 («sameAsPublishedOrCopy» : Bool)
  | readCA_3691_4 («inScope» : Bool)
  | readCA_3691_5 («inScope» : Bool)
  | readCA_3691_6 («controllerRequests» : Bool) («dispositions» : List String)
  | readCA_3695_3 («includedInRequiredRedemptionThen» : Bool)
  | readCA_3704_5 («authorizedByBoardAndAdditional» : Bool)
  | readCA_3709 («inScope» : Bool)
  | readCA_3722 («timeExpired» : Bool) («received» : List Nat)
  | readCA_3774 («inScope» : Bool)
  | readCA_3796 («writtenControllerDirective» : Bool)
  | readCA_3801 («inScope» : Bool)
  | readCA_3803 («input» : TaxLaw.DefaultSale.Agreement)
  | readCA_3806 («fraud» : Bool) («encumbrance» : TaxLaw.DefaultSale.Burden)
  | readCA_3963 («inScope» : Bool)
  | readCA_3970 («inScope» : Bool)
  | readCA_3436 («year» : Nat) («unpaidRealty» : Bool) («prior» : Bool) («possessory» : Bool) («errorKnown» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactDefaultSaleValue where
  | test (value : SourceReading.Decision (Bool))
  | instruction (value : SourceReading.Decision (String))
  | outCA_3691_6 (value : SourceReading.Decision (Option (List String)))
  | outCA_3722 (value : SourceReading.Decision (Option (List Nat)))
  | outCA_3803 (value : SourceReading.Decision (Except String TaxLaw.DefaultSale.AgreementResult))
  | outCA_3806 (value : SourceReading.Decision (Bool × Except String Bool))
  | outCA_3436 (value : SourceReading.Decision (Option TaxLaw.DefaultSale.Moment))
  deriving Repr, ToJson, DecidableEq

def enactDefaultSalePlan : EnactDefaultSaleInput → Plan EnactDefaultSaleValue
  | .readCA_3366 x =>
    ⟨"3366",[SingleDecisionsLaw.singleArticle DefaultSale.sameInformation.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3691_4 x =>
    ⟨"3691.4",[SingleDecisionsLaw.singleArticle DefaultSale.recordation.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3691_5 x =>
    ⟨"3691.5",[SingleDecisionsLaw.singleArticle DefaultSale.fileTrack.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3691_6 x1 x2 =>
    ⟨"3691.6",[SingleDecisionsLaw.singleArticle DefaultSale.reportAll.rule .outCA_3691_6
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_3695_3 x =>
    ⟨"3695.3",[SingleDecisionsLaw.singleArticle DefaultSale.includedAgency.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3704_5 x =>
    ⟨"3704.5",[SingleDecisionsLaw.singleArticle DefaultSale.advertise.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3709 x =>
    ⟨"3709",[SingleDecisionsLaw.singleArticle DefaultSale.acknowledgeDeed.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3722 x1 x2 =>
    ⟨"3722",[SingleDecisionsLaw.singleArticle DefaultSale.giveBoard.rule .outCA_3722
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_3774 x =>
    ⟨"3774",[SingleDecisionsLaw.singleArticle DefaultSale.stateRight.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3796 x =>
    ⟨"3796",[SingleDecisionsLaw.singleArticle DefaultSale.authorizeWritten.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3801 x =>
    ⟨"3801",[SingleDecisionsLaw.singleArticle DefaultSale.fileCopy.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3803 x =>
    ⟨"3803",[SingleDecisionsLaw.singleArticle DefaultSale.paidBefore.rule .outCA_3803
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3806 x1 x2 =>
    ⟨"3806",[SingleDecisionsLaw.singleArticle DefaultSale.sameConveyance.rule .outCA_3806
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_3963 x =>
    ⟨"3963",[SingleDecisionsLaw.singleArticle DefaultSale.determineParties.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3970 x =>
    ⟨"3970",[SingleDecisionsLaw.singleArticle DefaultSale.cumulative.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3436 x1 x2 x3 x4 x5 =>
    ⟨"3436",[SingleDecisionsLaw.singleArticle DefaultSale.defaultAt.rule .outCA_3436
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4,x5))]⟩

def enactDefaultSaleRule := readPlan enactDefaultSalePlan
theorem enactDefaultSale_cases (k : String) (x : EnactDefaultSaleInput) (v : Judgments EnactDefaultSaleValue) :
    resolve (enactDefaultSaleRule k) x = some v ↔ permits (enactDefaultSaleRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
