import TaxLaw.EarningsNotices
namespace TaxLaw.InformalCases
open Lean

inductive Task where
  | priorOffset (facts : ReleaseRefund.SettlementFacts)
  | worthlessClaim (facts : ReleaseRefund.Worthless)
  | paidPartial (facts : ReleaseRefund.PriorClaim)
  | refundReview (facts : ReleaseRefund.Comparison)
  | residenceAction (facts : ReleaseRefund.ResidenceAction)
  | mistakenRecipient (facts : ReleaseRefund.Misdirected)
  | earnedMessages (facts : ReleaseRefund.WageMessages)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | priorOffset (r : ReleaseRefund.CrossPayments)
  | worthlessClaim (r : ReleaseRefund.Allowed)
  | paidPartial (r : ReleaseRefund.Informal)
  | refundReview (r : ReleaseRefund.Challenge)
  | residenceAction (r : ReleaseRefund.Bar)
  | mistakenRecipient (r : ReleaseRefund.Direct)
  | earnedMessages (r : ReleaseRefund.EmployerNotice)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .priorOffset q => toJson q
    | .worthlessClaim q => toJson q
    | .paidPartial q => toJson q
    | .refundReview q => toJson q
    | .residenceAction q => toJson q
    | .mistakenRecipient q => toJson q
    | .earnedMessages q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .priorOffset x => return .priorOffset (← ReleaseRefund.settle x)
  | .worthlessClaim x => return .worthlessClaim (← ReleaseRefund.lostPosition x)
  | .paidPartial x => return .paidPartial (← ReleaseRefund.informalDate x)
  | .refundReview x => return .refundReview (← ReleaseRefund.compareLiability x)
  | .residenceAction x => return .residenceAction (← ReleaseRefund.afterAppeal x)
  | .mistakenRecipient x => return .mistakenRecipient (← ReleaseRefund.recovery x)
  | .earnedMessages x => return .earnedMessages (← ReleaseRefund.messages x)
end TaxLaw.InformalCases
