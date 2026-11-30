import TaxLaw.RecoveryOfCharitablePensions

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CollectiveLedgerTargetsQuery where
  | code431 (x : BargainedFundingCosts)
  | code433 (x : CooperativePension)
  deriving Repr, FromJson, ToJson

def fundingOfCollectivePensionsPlan : CollectiveLedgerTargetsQuery → Plan Effect
  | .code431 x => ⟨"US:431",multiFundingAccountRows x⟩
  | .code433 x => ⟨"US:433",allCooperativeFunding x⟩

abbrev fundingOfCollectivePensionsRule := readPlan fundingOfCollectivePensionsPlan
theorem fundingOfCollectivePensions_cases (k : String) (q : CollectiveLedgerTargetsQuery) (v : Judgments Effect) :
    resolve (fundingOfCollectivePensionsRule k) q = some v ↔ permits (fundingOfCollectivePensionsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
