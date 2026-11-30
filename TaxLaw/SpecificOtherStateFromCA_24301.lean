import TaxLaw.SingleArticleOutcomes
import TaxLaw.AcquisitionRestraints
import TaxLaw.CarryPeriods
import TaxLaw.CorporateRestrictions
import TaxLaw.EmployerPolicy
import TaxLaw.FiduciaryIncome
import TaxLaw.FoodProducts
import TaxLaw.ForeignCompany
import TaxLaw.ForeignInclusions
import TaxLaw.IndustrialProducts
import TaxLaw.InfrastructureReceipts
import TaxLaw.ListedIncome
import TaxLaw.LossReading
import TaxLaw.NonprofitProducts
import TaxLaw.PrintedProducts
import TaxLaw.RetailLease
import TaxLaw.TrustReceipt
import TaxLaw.ValueAndInsured
import TaxLaw.WaterAndConstructionGrants

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificOtherStateFromCA_24301Test where
  | byCA_24301 («facts» : TaxLaw.Lender.Reconciled)
  | byCA_17087_6 («facts» : TaxLaw.Listed.Member)
  | byCA_24272_2 («facts» : TaxLaw.Listed.Policy)
  | byCA_24276 («facts» : TaxLaw.Listed.Water)
  | byCA_18155 («facts» : TaxLaw.Periods.PersonLoss)
  | byCA_24323 («facts» : TaxLaw.NonDomestic.Fixture)
  | byCA_24442_5 («facts» : TaxLaw.Overhead.PersonalService)
  | byCA_24302 («facts» : TaxLaw.Proceeds.Surrender)
  | byCA_6352 («facts» : TaxLaw.Products.Sector)
  | byCA_6354 («facts» : TaxLaw.Products.Sector)
  | byCA_6356 («facts» : TaxLaw.Products.Sector)
  | byCA_6357 («facts» : TaxLaw.Products.Sector)
  | byCA_6358_2 («facts» : TaxLaw.Products.Sector)
  | byCA_6358_4 («facts» : TaxLaw.Products.Sector)
  | byCA_6359_1 («facts» : TaxLaw.Products.SpecialMeal)
  | byCA_6359_3 («facts» : TaxLaw.Products.Seller)
  | byCA_6359_7 («iceOrDryIcePackingAndShipping» : Bool × Bool)
  | byCA_6360_1 («facts» : TaxLaw.Products.Seller)
  | byCA_6360 («facts» : TaxLaw.Products.Seller)
  | byCA_6361_5 («facts» : TaxLaw.Products.Seller)
  | byCA_6362_3 («facts» : TaxLaw.Products.Publications)
  | byCA_6363_2 («facts» : TaxLaw.Products.Seller)
  | byCA_6363_7 («facts» : TaxLaw.Products.SpecialMeal)
  | byCA_6363_8 («facts» : TaxLaw.Products.SpecialMeal)
  | byCA_6366_5 («facts» : TaxLaw.Products.Sector)
  deriving Repr, ToJson, FromJson

inductive SpecificOtherStateFromCA_24301Result where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | signedAmountOrCount (value : SourceReading.Decision (Int))
  | resultCA_24276 (value : SourceReading.Decision (Nat × Nat))
  | resultCA_24323 (value : SourceReading.Decision (String × Nat))
  | resultCA_24442_5 (value : SourceReading.Decision (Nat × Nat × String))
  | resultCA_6352 (value : SourceReading.Decision (TaxLaw.Products.Effect))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def specificOtherStateFromCA_24301Plan : SpecificOtherStateFromCA_24301Test → Plan SpecificOtherStateFromCA_24301Result
  | .byCA_24301 x =>
    ⟨"24301",[singleArticle Lender.corporateExclusions.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17087_6 x =>
    ⟨"17087.6",[singleArticle Listed.interestInLLC.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24272_2 x =>
    ⟨"24272.2",[singleArticle Listed.entityLife.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24276 x =>
    ⟨"24276",[singleArticle Listed.stateWater.rule .resultCA_24276
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_18155 x =>
    ⟨"18155",[singleArticle LossReading.statePerson.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24323 x =>
    ⟨"24323",[singleArticle NonDomestic.efficiency.rule .resultCA_24323
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24442_5 x =>
    ⟨"24442.5",[singleArticle Overhead.wagesCA.rule .resultCA_24442_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24302 x =>
    ⟨"24302",[singleArticle Proceeds.surrender.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6352 x =>
    ⟨"6352",[singleArticle Products.bar.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6354 x =>
    ⟨"6354",[singleArticle Products.californiaGold.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6356 x =>
    ⟨"6356",[singleArticle Products.builder.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6357 x =>
    ⟨"6357",[singleArticle Products.airMotor.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6358_2 x =>
    ⟨"6358.2",[singleArticle Products.litter.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6358_4 x =>
    ⟨"6358.4",[singleArticle Products.animalDrug.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6359_1 x =>
    ⟨"6359.1",[singleArticle Products.aboard.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6359_3 x =>
    ⟨"6359.3",[singleArticle Products.flag.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6359_7 x =>
    ⟨"6359.7",[singleArticle Products.ice.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6360_1 x =>
    ⟨"6360.1",[singleArticle Products.pin.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6360 x =>
    ⟨"6360",[singleArticle Products.warBracelet.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6361_5 x =>
    ⟨"6361.5",[singleArticle Products.yearbook.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6362_3 x =>
    ⟨"6362.3",[singleArticle Products.subscriptions.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6363_2 x =>
    ⟨"6363.2",[singleArticle Products.auction.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6363_7 x =>
    ⟨"6363.7",[singleArticle Products.mealsDelivered.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6363_8 x =>
    ⟨"6363.8",[singleArticle Products.veteransMeal.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6366_5 x =>
    ⟨"6366.5",[singleArticle Products.endangered.rule .resultCA_6352
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificOtherStateFromCA_24301Rule := readPlan specificOtherStateFromCA_24301Plan
theorem specificOtherStateFromCA_24301_cases (k : String) (x : SpecificOtherStateFromCA_24301Test) (v : Judgments SpecificOtherStateFromCA_24301Result) :
    resolve (specificOtherStateFromCA_24301Rule k) x = some v ↔ permits (specificOtherStateFromCA_24301Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
