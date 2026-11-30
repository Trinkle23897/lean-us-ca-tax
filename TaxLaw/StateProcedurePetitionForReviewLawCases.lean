import TaxLaw.StateProcedurePetitionForReviewExamples
namespace TaxLaw.StateProcedurePetitionForReviewLawCases
open Lean

inductive Task where
  | textStateProcedurePetitionForReview (facts : StateProcedurePetitionForReviewLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedurePetitionForReview (r : StateProcedurePetitionForReviewLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedurePetitionForReview q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedurePetitionForReview x => return .textStateProcedurePetitionForReview (StateProcedurePetitionForReviewLaw.consequence x)
end TaxLaw.StateProcedurePetitionForReviewLawCases
