import TaxLaw.FranchiseMisdirectedDeposit
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive MistakenIncomePaymentsQuestion where
  | ca19043 (facts : DeficiencyAccount)
  | ca19051 (facts : MathOmission)
  | ca19368 (facts : WrongDeposit)
  | ca19411 (facts : MistakenRefundSuit)
  deriving Repr, ToJson, FromJson

def mistakenIncomePaymentsPlan : MistakenIncomePaymentsQuestion → Plan Effect
  | .ca19043 x => deficiencyAmountRows "19043" x
  | .ca19051 x => arithmeticRows "19051" x
  | .ca19368 x => depositRecoveryRows "19368" x
  | .ca19411 x => recaptureSuitRows "19411" x

abbrev mistakenIncomePaymentsRule := readPlan mistakenIncomePaymentsPlan
theorem mistakenIncomePayments_cases (key : String) (x : MistakenIncomePaymentsQuestion) (v : Judgments Effect) :
    resolve (mistakenIncomePaymentsRule key) x = some v ↔ permits (mistakenIncomePaymentsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
