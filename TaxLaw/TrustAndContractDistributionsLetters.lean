import TaxLaw.StateCostAfterEmployerTransfer

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TrustAndContractDistributionsQuery where
  | code402 (x : EmployeeTaxChoices)
  | code402A (x : DesignatedPlanYear)
  | code403 (x : AnnuityEmployer)
  deriving Repr, FromJson, ToJson

def amountsFromEmployerPlansPlan : TrustAndContractDistributionsQuery → Plan Effect
  | .code402 x => ⟨"US:402",employeeTrustTaxRows x⟩
  | .code402A x => ⟨"US:402A",designatedRothRows x⟩
  | .code403 x => ⟨"US:403",employerAnnuityRows x⟩

abbrev amountsFromEmployerPlansRule := readPlan amountsFromEmployerPlansPlan
theorem amountsFromEmployerPlans_cases (k : String) (q : TrustAndContractDistributionsQuery) (v : Judgments Effect) :
    resolve (amountsFromEmployerPlansRule k) q = some v ↔ permits (amountsFromEmployerPlansRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
