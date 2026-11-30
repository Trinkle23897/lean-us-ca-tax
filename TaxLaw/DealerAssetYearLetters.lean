import TaxLaw.TraderPeriodValuation

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DealerAssetYearQuery where
  | code475 (x : DealerPeriod)
  deriving Repr, FromJson, ToJson

def marketValuesByPeriodPlan : DealerAssetYearQuery → Plan Effect
  | .code475 x => ⟨"US:475",securitiesUnder475 x⟩

abbrev marketValuesByPeriodRule := readPlan marketValuesByPeriodPlan
theorem marketValuesByPeriod_cases (k : String) (q : DealerAssetYearQuery) (v : Judgments Effect) :
    resolve (marketValuesByPeriodRule k) q = some v ↔ permits (marketValuesByPeriodRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
