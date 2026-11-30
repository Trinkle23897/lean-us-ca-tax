import TaxLaw.InterestFreeMonthlyPenalty
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TimelinessChargesQuestion where
  | ca19131 (facts : NonfilingCharge)
  | ca19132 (facts : PaymentPenaltyYear)
  | ca19133 (facts : IncomeDemandPenalty)
  | ca19135 (facts : EntityFilingDefault)
  deriving Repr, ToJson, FromJson

def timelinessChargesPlan : TimelinessChargesQuestion → Plan Effect
  | .ca19131 x => nonfilingRows "19131" x
  | .ca19132 x => latePaymentRows "19132" x
  | .ca19133 x => demandPenaltyRows "19133" x
  | .ca19135 x => suspendedBusinessRows "19135" x

abbrev timelinessChargesRule := readPlan timelinessChargesPlan
theorem timelinessCharges_cases (key : String) (x : TimelinessChargesQuestion) (v : Judgments Effect) :
    resolve (timelinessChargesRule key) x = some v ↔ permits (timelinessChargesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
