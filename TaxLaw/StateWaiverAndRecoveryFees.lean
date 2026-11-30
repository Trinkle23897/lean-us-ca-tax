import TaxLaw.TimelinessWaiver
import TaxLaw.CostsOfEnforcement
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive WaiverAndRecoveryFeesQuestion where
  | ca19132x5 (facts : OneWaiverRequest)
  | ca19134 (facts : UnhonoredTender)
  | ca19254 (facts : CostFeeDocket)
  deriving Repr, ToJson, FromJson

def waiverAndRecoveryFeesPlan : WaiverAndRecoveryFeesQuestion → Plan Effect
  | .ca19132x5 x => penaltyWaiverRows "19132.5" x
  | .ca19134 x => returnedTaxPaymentRows "19134" x
  | .ca19254 x => feeRecoveryRows "19254" x

abbrev waiverAndRecoveryFeesRule := readPlan waiverAndRecoveryFeesPlan
theorem waiverAndRecoveryFees_cases (key : String) (x : WaiverAndRecoveryFeesQuestion) (v : Judgments Effect) :
    resolve (waiverAndRecoveryFeesRule key) x = some v ↔ permits (waiverAndRecoveryFeesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
