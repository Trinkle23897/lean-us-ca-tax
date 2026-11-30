import TaxLaw.FutureRetireeHealthPayments

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EarmarkingPensionCashQuery where
  | code420 (x : PensionAssetsMoved)
  deriving Repr, FromJson, ToJson

def pensionFundsForMedicalPlan : EarmarkingPensionCashQuery → Plan Effect
  | .code420 x => ⟨"US:420",transferredRetireeAssets x⟩

abbrev pensionFundsForMedicalRule := readPlan pensionFundsForMedicalPlan
theorem pensionFundsForMedical_cases (k : String) (q : EarmarkingPensionCashQuery) (v : Judgments Effect) :
    resolve (pensionFundsForMedicalRule k) q = some v ↔ permits (pensionFundsForMedicalRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
