import TaxLaw.EmployeeFringeValue

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive NoncashPayrollClausesFacts where
  | secUS_105 (facts : EmployerMedical105)
  | secUS_106 (facts : HealthContribution106)
  | secUS_119 (facts : MealsOrHome)
  | secUS_125 (facts : ChoicePlan125)
  | secUS_132 (facts : Fringe132)
  deriving Repr, ToJson, FromJson

def employerBenefitsPlan : NoncashPayrollClausesFacts → Plan Effect
  | .secUS_105 x => ⟨"US:105",medicalPayments105 x⟩
  | .secUS_106 x => ⟨"US:106",premiumCase106 x⟩
  | .secUS_119 x => ⟨"US:119",employerBenefits119 x⟩
  | .secUS_125 x => ⟨"US:125",cafeteriaPayroll x⟩
  | .secUS_132 x => ⟨"US:132",otherFringes132 x⟩

def employerBenefitsRule := readPlan employerBenefitsPlan
theorem employerBenefits_cases (k : String) (x : NoncashPayrollClausesFacts) (v : Judgments Effect) :
    resolve (employerBenefitsRule k) x = some v ↔ permits (employerBenefitsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
