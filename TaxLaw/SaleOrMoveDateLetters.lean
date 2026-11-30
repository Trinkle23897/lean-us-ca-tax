import TaxLaw.FormerResidencePortability

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SaleOrMoveDateQuery where
  | tax69z5 (x : FormerRelocation)
  | tax69z6 (x : HomeRelocation)
  deriving Repr, FromJson, ToJson

def baseTransferToResidencePlan : SaleOrMoveDateQuery → Plan Effect
  | .tax69z5 x => ⟨"69.5",saleUnderPriorRules x⟩
  | .tax69z6 x => ⟨"69.6",residencePortability x⟩

abbrev baseTransferToResidenceRule := readPlan baseTransferToResidencePlan
theorem baseTransferToResidence_cases (k : String) (q : SaleOrMoveDateQuery) (v : Judgments Effect) :
    resolve (baseTransferToResidenceRule k) q = some v ↔ permits (baseTransferToResidenceRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
