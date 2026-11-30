import TaxLaw.SingleArticleOutcomes
import TaxLaw.CarryBenefit
import TaxLaw.CivilExclusion
import TaxLaw.ClosedRefundPeriods
import TaxLaw.EntityElection
import TaxLaw.FederalCutoff
import TaxLaw.FirstContribution
import TaxLaw.FutureAccounts
import TaxLaw.IncomeSitus
import TaxLaw.IndividualRules
import TaxLaw.IndustrialProducts
import TaxLaw.MedicalProducts
import TaxLaw.NonprofitProducts
import TaxLaw.OtherState
import TaxLaw.PreservedLand
import TaxLaw.PrintedProducts
import TaxLaw.ReceiptsOfNonresidents
import TaxLaw.Residency
import TaxLaw.ResidentTrustCredits
import TaxLaw.TaxDeduction
import TaxLaw.Unincorporated
import TaxLaw.UtilityPayments

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificOtherStateFromCA_6368_5Test where
  | byCA_6368_5 («facts» : TaxLaw.Products.Sector)
  | byCA_6368_7 («facts» : TaxLaw.Products.Sector)
  | byCA_6369_1 («facts» : TaxLaw.Products.Medical)
  | byCA_6369_2 («facts» : TaxLaw.Products.Medical)
  | byCA_6369_5 («facts» : TaxLaw.Products.Medical)
  | byCA_6374 («facts» : TaxLaw.Products.Seller)
  | byCA_6375 («facts» : TaxLaw.Products.Seller)
  | byCA_6376_5 («facts» : TaxLaw.Products.Seller)
  | byCA_6379_5 («facts» : TaxLaw.Products.Publications)
  | byCA_6379 («facts» : TaxLaw.Products.Sector)
  | byCA_18003 («facts» : TaxLaw.Reciprocal.Fiduciary)
  | byCA_18011 («facts» : TaxLaw.Reciprocal.StateFacts)
  | byCA_17131_3 («facts» : TaxLaw.Recovery.EnergyGrant)
  | byCA_24303 («facts» : TaxLaw.Recovery.EnergyGrant)
  | byCA_17151_1 («facts» : TaxLaw.Redress.EmployerPlan)
  | byCA_17151_2 («facts» : TaxLaw.Redress.General)
  | byCA_17156_1 («facts» : TaxLaw.Redress.Confinement)
  | byCA_17016 («facts» : TaxLaw.Residency.Presumption)
  | byCA_17142 («facts» : TaxLaw.SALT.CreditAdjustment)
  | byCA_17952 («facts» : TaxLaw.Situs.Intangible)
  | byCA_17953 («facts» : TaxLaw.Situs.Distribution)
  | byCA_17936 («facts» : TaxLaw.StateOwner.Business)
  | byCA_17946 («facts» : TaxLaw.StateOwner.Business)
  | byCA_17948_2 («facts» : TaxLaw.StateOwner.Business)
  | byCA_19907 («facts» : TaxLaw.Conform.Test)
  deriving Repr, ToJson, FromJson

inductive SpecificOtherStateFromCA_6368_5Result where
  | resultCA_6368_5 (value : SourceReading.Decision (TaxLaw.Products.Effect))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_18003 (value : SourceReading.Decision (Bool × Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_17131_3 (value : SourceReading.Decision (Nat × Nat × Nat))
  | resultCA_17016 (value : SourceReading.Decision (Option Bool))
  | signedAmountOrCount (value : SourceReading.Decision (Int))
  | resultCA_19907 (value : SourceReading.Decision (Option TaxLaw.Date))
  deriving Repr, ToJson, DecidableEq

def specificOtherStateFromCA_6368_5Plan : SpecificOtherStateFromCA_6368_5Test → Plan SpecificOtherStateFromCA_6368_5Result
  | .byCA_6368_5 x =>
    ⟨"6368.5",[singleArticle Products.rail.rule .resultCA_6368_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6368_7 x =>
    ⟨"6368.7",[singleArticle Products.calTrans.rule .resultCA_6368_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6369_1 x =>
    ⟨"6369.1",[singleArticle Products.dialysis.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6369_2 x =>
    ⟨"6369.2",[singleArticle Products.mobility.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6369_5 x =>
    ⟨"6369.5",[singleArticle Products.oxygen.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6374 x =>
    ⟨"6374",[singleArticle Products.mealAtCost.rule .resultCA_6368_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6375 x =>
    ⟨"6375",[singleArticle Products.assisted.rule .resultCA_6368_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6376_5 x =>
    ⟨"6376.5",[singleArticle Products.commonKitchen.rule .resultCA_6368_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6379_5 x =>
    ⟨"6379.5",[singleArticle Products.printedAds.rule .resultCA_6368_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6379 x =>
    ⟨"6379",[singleArticle Products.usedHome.rule .resultCA_6368_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_18003 x =>
    ⟨"18003",[singleArticle Reciprocal.trustResident.rule .resultCA_18003
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_18011 x =>
    ⟨"18011",[singleArticle Reciprocal.denied.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17131_3 x =>
    ⟨"17131.3",[singleArticle Recovery.recoveryAct.rule .resultCA_17131_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24303 x =>
    ⟨"24303",[singleArticle Recovery.corporateRecoveryAct.rule .resultCA_17131_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17151_1 x =>
    ⟨"17151.1",[singleArticle Redress.caEmployer.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17151_2 x =>
    ⟨"17151.2",[singleArticle Redress.caFunded.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17156_1 x =>
    ⟨"17156.1",[singleArticle Redress.state.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17016 x =>
    ⟨"17016",[singleArticle Residency.presumptions.rule .resultCA_17016
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17142 x =>
    ⟨"17142",[singleArticle SALT.stateCredits.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17952 x =>
    ⟨"17952",[singleArticle Situs.intangibleRule.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17953 x =>
    ⟨"17953",[singleArticle Situs.trustRule.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17936 x =>
    ⟨"17936",[singleArticle StateOwner.lp15.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17946 x =>
    ⟨"17946",[singleArticle StateOwner.llc15.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17948_2 x =>
    ⟨"17948.2",[singleArticle StateOwner.llp15.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19907 x =>
    ⟨"19907",[singleArticle StateOwner.referred.rule .resultCA_19907
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificOtherStateFromCA_6368_5Rule := readPlan specificOtherStateFromCA_6368_5Plan
theorem specificOtherStateFromCA_6368_5_cases (k : String) (x : SpecificOtherStateFromCA_6368_5Test) (v : Judgments SpecificOtherStateFromCA_6368_5Result) :
    resolve (specificOtherStateFromCA_6368_5Rule k) x = some v ↔ permits (specificOtherStateFromCA_6368_5Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
