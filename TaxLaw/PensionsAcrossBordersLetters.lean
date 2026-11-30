import TaxLaw.WhichEmployerDeducts
import TaxLaw.YearOfForeignPensionExpense

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PensionsAcrossBordersQuery where
  | code404A (x : OverseasPensionLedger)
  | code406 (x : RetirementLaw.AffiliatedPay)
  | code407 (x : RetirementLaw.AffiliatedPay)
  deriving Repr, FromJson, ToJson

def nonlocalPensionEmployeesPlan : PensionsAcrossBordersQuery → Plan Effect
  | .code404A x => ⟨"US:404A",deferredForeignExpenseRows x⟩
  | .code406 x => ⟨"US:406",employeesOfAffiliateRows true x⟩
  | .code407 x => ⟨"US:407",employeesOfAffiliateRows false x⟩

abbrev nonlocalPensionEmployeesRule := readPlan nonlocalPensionEmployeesPlan
theorem nonlocalPensionEmployees_cases (k : String) (q : PensionsAcrossBordersQuery) (v : Judgments Effect) :
    resolve (nonlocalPensionEmployeesRule k) q = some v ↔ permits (nonlocalPensionEmployeesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
