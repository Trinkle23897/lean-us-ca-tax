import TaxLaw.SingleArticleOutcomes
import TaxLaw.TrustReceipts

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificProceedsTest where
  | byCA_4656_5 («facts» : TaxLaw.Date)
  deriving Repr, ToJson, FromJson

inductive SpecificProceedsResult where
  | resultCA_4656_5 (value : SourceReading.Decision (Option (Nat × Nat)))
  deriving Repr, ToJson, DecidableEq

def specificProceedsPlan : SpecificProceedsTest → Plan SpecificProceedsResult
  | .byCA_4656_5 x =>
    ⟨"4656.5",[singleArticle SaleProceeds.redeemFeePortions.rule .resultCA_4656_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificProceedsRule := readPlan specificProceedsPlan
theorem specificProceeds_cases (k : String) (x : SpecificProceedsTest) (v : Judgments SpecificProceedsResult) :
    resolve (specificProceedsRule k) x = some v ↔ permits (specificProceedsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
