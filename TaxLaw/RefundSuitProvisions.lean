import TaxLaw.RefundSuitClocks

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RefundPeriods where
  | error (facts : LiteralLaw.ReturnedAmount)
  | period (facts : FederalSuitPeriod)
  | interest (facts : LiteralLaw.ReturnedAmount)
  | suit (facts : LiteralLaw.ReturnedAmount)
  deriving Repr, ToJson, FromJson

def refundPeriodPlan : RefundPeriods → Plan Effect
  | .error x => ⟨"US:6514",errorRows x⟩
  | .period x => ⟨"US:6532",federalSuitRows x⟩
  | .interest x => ⟨"US:6602",[refundInterestLine x]⟩
  | .suit x => ⟨"US:7405",erroneousRecoveryRows x⟩

def refundLimitRule := readPlan refundPeriodPlan
theorem refundLimit_cases (k : String) (x : RefundPeriods) (v : Judgments Effect) :
    resolve (refundLimitRule k) x = some v ↔ permits (refundLimitRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
