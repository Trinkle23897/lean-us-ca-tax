import TaxLaw.WaterEdgeAndTestedProfit

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ForeignTransactions where
  | classification954 (x : CompanyBaseSchedule)
  deriving Repr, FromJson, ToJson

def baseCompaniesPlan : ForeignTransactions → Plan Effect
  | .classification954 x => ⟨"US:954",completeForeignBase x⟩

abbrev baseCompaniesRule := readPlan baseCompaniesPlan
theorem baseCompanies_cases (k : String) (q : ForeignTransactions) (v : Judgments Effect) :
    resolve (baseCompaniesRule k) q = some v ↔ permits (baseCompaniesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
