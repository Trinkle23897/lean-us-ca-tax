import TaxLaw.ExporterGroupReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StockOfExporter where
  | owners995 (x : OwnershipOfDISC)
  | priority996 (x : OwnershipOfDISC)
  | basis997 (x : DISCPropertyPayment)
  deriving Repr, FromJson, ToJson

def discDistributionsPlan : StockOfExporter → Plan Effect
  | .owners995 x => ⟨"US:995",shareholder995Rows x⟩
  | .priority996 x => ⟨"US:996",distributions996Rows x⟩
  | .basis997 x => ⟨"US:997",basis997Rows x⟩

abbrev discDistributionsRule := readPlan discDistributionsPlan
theorem discDistributions_cases (k : String) (q : StockOfExporter) (v : Judgments Effect) :
    resolve (discDistributionsRule k) q = some v ↔ permits (discDistributionsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
