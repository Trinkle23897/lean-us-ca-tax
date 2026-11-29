import TaxLaw.SanctionNotice
namespace TaxLaw.AccurateCases
open Lean

inductive Task where
  | accuracyReview (facts : Sanctions.Filed)
  | corporateGap (facts : Sanctions.Exceptional)
  | reviewNotice (facts : Sanctions.Action)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | accuracyReview (r : Sanctions.TwoPortions)
  | corporateGap (r : Sanctions.Separate)
  | reviewNotice (r : Sanctions.Notices)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .accuracyReview q => toJson q
    | .corporateGap q => toJson q
    | .reviewNotice q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .accuracyReview x => return .accuracyReview (← Sanctions.recompute x)
  | .corporateGap x => return .corporateGap (← Sanctions.companyGap x)
  | .reviewNotice x => return .reviewNotice (← Sanctions.approvalPair x)
end TaxLaw.AccurateCases
