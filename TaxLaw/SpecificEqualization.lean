import TaxLaw.SingleArticleOutcomes
import TaxLaw.BoardExchange
import TaxLaw.DistrictPortions
import TaxLaw.JointBoards
import TaxLaw.LastEqualized
import TaxLaw.MarketEvidence

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificEqualizationTest where
  | byCA_1609_8 («facts» : TaxLaw.CountyMarket.Sale)
  | byCA_1752_1 («ordainedYears» : List Nat)
  | byCA_1815 («facts» : TaxLaw.CountyMarket.Sale)
  | byCA_2134 («facts» : TaxLaw.CountyEqualization.District)
  deriving Repr, ToJson, FromJson

inductive SpecificEqualizationResult where
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def specificEqualizationPlan : SpecificEqualizationTest → Plan SpecificEqualizationResult
  | .byCA_1609_8 x =>
    ⟨"1609.8",[singleArticle CountyEqualization.followComparables.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1752_1 x =>
    ⟨"1752.1",[singleArticle CountyEqualization.minimumTerm.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1815 x =>
    ⟨"1815",[singleArticle CountyEqualization.stateComparable.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_2134 x =>
    ⟨"2134",[singleArticle CountyEqualization.aggregateLimit.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificEqualizationRule := readPlan specificEqualizationPlan
theorem specificEqualization_cases (k : String) (x : SpecificEqualizationTest) (v : Judgments SpecificEqualizationResult) :
    resolve (specificEqualizationRule k) x = some v ↔ permits (specificEqualizationRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
