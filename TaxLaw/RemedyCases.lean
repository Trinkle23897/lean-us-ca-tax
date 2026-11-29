import TaxLaw.StateRemedies
namespace TaxLaw.RemedyCases
open Lean

inductive Task where
  | firstClaim (facts : Remedy.YoungClaim)
  | assessmentPair (facts : Remedy.ExaminationPair)
  | refundCourt (facts : Remedy.RefundSuit)
  | taxDebts (facts : Remedy.Liability)
  | underpaidDays (facts : Remedy.Arrear)
  | interestReturn (facts : Remedy.TwoInterest)
  | returnDeposit (facts : Remedy.Reserve)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | firstClaim (r : Remedy.Collectible)
  | assessmentPair (r : Remedy.BothWindows)
  | refundCourt (r : Remedy.BothSuits)
  | taxDebts (r : Remedy.RecoveryClocks)
  | underpaidDays (r : Remedy.Charge)
  | interestReturn (r : Remedy.BothYield)
  | returnDeposit (r : Remedy.Unused)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .firstClaim q => toJson q
    | .assessmentPair q => toJson q
    | .refundCourt q => toJson q
    | .taxDebts q => toJson q
    | .underpaidDays q => toJson q
    | .interestReturn q => toJson q
    | .returnDeposit q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .firstClaim x => return .firstClaim (← Remedy.originalRefund x)
  | .assessmentPair x => return .assessmentPair (← Remedy.compareExams x)
  | .refundCourt x => return .refundCourt (← Remedy.compareSuits x)
  | .taxDebts x => return .taxDebts (← Remedy.recoverClocks x)
  | .underpaidDays x => return .underpaidDays (← Remedy.afterNotice x)
  | .interestReturn x => return .interestReturn (← Remedy.interestCheck x)
  | .returnDeposit x => return .returnDeposit (← Remedy.payReserve x)
end TaxLaw.RemedyCases
