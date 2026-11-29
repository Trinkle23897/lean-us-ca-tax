import TaxLaw.ListedDebt
namespace TaxLaw.LiabilityCases
open Lean

inductive Task where
  | dualProtest (facts : Disputes.Both)
  | mathChange (facts : Disputes.Arithmetic)
  | firmAdjustment (facts : Disputes.Partnership)
  | immediateReview (facts : Disputes.Pair)
  | wrongRefundInterest (facts : Disputes.RefundPair)
  | deferredInterest (facts : Disputes.DelayFacts)
  | voluntaryState (facts : Disputes.Agreement)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | dualProtest (r : Disputes.Access)
  | mathChange (r : Disputes.MathEffect)
  | firmAdjustment (r : Disputes.Imputed)
  | immediateReview (r : Disputes.AccessAfter)
  | wrongRefundInterest (r : Disputes.RefundCorrection)
  | deferredInterest (r : Disputes.Across)
  | voluntaryState (r : Disputes.Relief)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .dualProtest q => toJson q
    | .mathChange q => toJson q
    | .firmAdjustment q => toJson q
    | .immediateReview q => toJson q
    | .wrongRefundInterest q => toJson q
    | .deferredInterest q => toJson q
    | .voluntaryState q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .dualProtest x => return .dualProtest (← Disputes.reviewPetitions x)
  | .mathChange x => return .mathChange (← Disputes.mathNotices x)
  | .firmAdjustment x => return .firmAdjustment (← Disputes.evaluateFirm x)
  | .immediateReview x => return .immediateReview (← Disputes.immediate x)
  | .wrongRefundInterest x => return .wrongRefundInterest (← Disputes.correction x)
  | .deferredInterest x => return .deferredInterest (← Disputes.delays x)
  | .voluntaryState x => return .voluntaryState (← Disputes.examineAgreement x)
end TaxLaw.LiabilityCases
