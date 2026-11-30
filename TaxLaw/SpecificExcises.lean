import TaxLaw.SingleArticleOutcomes
import TaxLaw.AuthorizedWager
import TaxLaw.CollectionPeriod
import TaxLaw.DifferentLiens
import TaxLaw.TwoPetitions

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificExcisesTest where
  | byCA_30212 («facts» : TaxLaw.ExciseSecurity.Amounts)
  | byCA_38401 («facts» : TaxLaw.Date)
  | byCA_40051 («facts» : TaxLaw.Date)
  | byCA_40053 («requiredButNotOrdinarilyBilled» : Bool)
  | byCA_60362 («facts» : TaxLaw.ExciseSecurity.Amounts)
  | byCA_7728 («facts» : TaxLaw.ExciseSecurity.Amounts)
  | byCA_8751 («facts» : TaxLaw.Date)
  | byUS_4403 («facts» : TaxLaw.SpecialExcise.Gaming)
  | byUS_4904 («assessedDistinctConcurrentActivitiesWithoutExceptions» : List Nat)
  deriving Repr, ToJson, FromJson

inductive SpecificExcisesResult where
  | resultCA_30212 (value : SourceReading.Decision (Nat × String))
  | resultCA_38401 (value : SourceReading.Decision (TaxLaw.Date))
  | resultCA_40053 (value : SourceReading.Decision (List String))
  | instruction (value : SourceReading.Decision (String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def specificExcisesPlan : SpecificExcisesTest → Plan SpecificExcisesResult
  | .byCA_30212 x =>
    ⟨"30212",[singleArticle ExciseAssessment.promptSale_30212.rule .resultCA_30212
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_38401 x =>
    ⟨"38401",[singleArticle ExciseAssessment.scaled_38401.rule .resultCA_38401
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_40051 x =>
    ⟨"40051",[singleArticle ExciseAssessment.energy_40051.rule .resultCA_38401
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_40053 x =>
    ⟨"40053",[singleArticle ExciseAssessment.unbilled_40053.rule .resultCA_40053
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_60362 x =>
    ⟨"60362",[singleArticle ExciseAssessment.promptSale_60362.rule .resultCA_30212
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7728 x =>
    ⟨"7728",[singleArticle ExciseAssessment.promptSale_7728.rule .resultCA_30212
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_8751 x =>
    ⟨"8751",[singleArticle ExciseAssessment.useQuarter_8751.rule .resultCA_38401
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_4403 x =>
    ⟨"US:4403",[singleArticle SpecialExcise.gamblingDays.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_4904 x =>
    ⟨"US:4904",[singleArticle SpecialExcise.pursuits.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificExcisesRule := readPlan specificExcisesPlan
theorem specificExcises_cases (k : String) (x : SpecificExcisesTest) (v : Judgments SpecificExcisesResult) :
    resolve (specificExcisesRule k) x = some v ↔ permits (specificExcisesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
