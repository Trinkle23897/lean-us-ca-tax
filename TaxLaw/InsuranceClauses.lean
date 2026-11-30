import TaxLaw.BenefitsOnDeathAndIllness

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InsuranceClausesFacts where
  | secUS_101 (facts : InsurancePayments101)
  deriving Repr, ToJson, FromJson

def insurancePaymentsPlan : InsuranceClausesFacts → Plan Effect
  | .secUS_101 x => ⟨"US:101",payout101 x⟩

def insurancePaymentsRule := readPlan insurancePaymentsPlan
theorem insurancePayments_cases (k : String) (x : InsuranceClausesFacts) (v : Judgments Effect) :
    resolve (insurancePaymentsRule k) x = some v ↔ permits (insurancePaymentsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
