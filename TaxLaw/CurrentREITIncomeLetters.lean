import TaxLaw.TrustPayoutLedgers

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CurrentREITIncomeQuery where
  | code857 (x : TrustLedgers)
  deriving Repr, FromJson, ToJson

def trustIncomeRecordsPlan : CurrentREITIncomeQuery → Plan Effect
  | .code857 x => ⟨"US:857",earningsOfReit x⟩

abbrev trustIncomeRecordsRule := readPlan trustIncomeRecordsPlan
theorem trustIncomeRecords_cases (k : String) (q : CurrentREITIncomeQuery) (v : Judgments Effect) :
    resolve (trustIncomeRecordsRule k) q = some v ↔ permits (trustIncomeRecordsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
