import TaxLaw.StatuteFormats
import TaxLaw.CarrierPrices
import TaxLaw.GroceryAssessments
import TaxLaw.HotelClearance
import TaxLaw.IndividualRules
import TaxLaw.RetailObjects

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLevyInput where
  | readCA_7237 («input» : Unit)
  | readCA_7283_51 («input» : TaxLaw.Date × Bool × Bool)
  | readCA_7284_13 («input» : Unit)
  | readCA_7284_8 («input» : Unit)
  | readCA_7287_4 («input» : TaxLaw.Levy.Item × Nat)
  | readCA_7287_8 («input» : Unit)
  deriving Repr, ToJson, FromJson

inductive EnactLevyValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_7283_51 (value : SourceReading.Decision (Option TaxLaw.Date))
  | outCA_7287_4 (value : SourceReading.Decision (Nat × String))
  | outCA_7287_8 (value : SourceReading.Decision (String × String))
  deriving Repr, ToJson, DecidableEq

def enactLevyPlan : EnactLevyInput → Plan EnactLevyValue
  | .readCA_7237 x =>
    ⟨"7237",[SingleDecisionsLaw.singleArticle Levy.highway.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7283_51 x =>
    ⟨"7283.51",[SingleDecisionsLaw.singleArticle Levy.nominalSuit.rule .outCA_7283_51
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7284_13 x =>
    ⟨"7284.13",[SingleDecisionsLaw.singleArticle Levy.construction.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7284_8 x =>
    ⟨"7284.8",[SingleDecisionsLaw.singleArticle Levy.groceryName.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7287_4 x =>
    ⟨"7287.4",[SingleDecisionsLaw.singleArticle Levy.collection.rule .outCA_7287_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7287_8 x =>
    ⟨"7287.8",[SingleDecisionsLaw.singleArticle Levy.markingRules.rule .outCA_7287_8
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactLevyRule := readPlan enactLevyPlan
theorem enactLevy_cases (k : String) (x : EnactLevyInput) (v : Judgments EnactLevyValue) :
    resolve (enactLevyRule k) x = some v ↔ permits (enactLevyRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
