import TaxLaw.ExportCommissionLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DomesticExportTests where
  | domestic991 (x : DomesticExporter)
  | status992 (x : DomesticExporter)
  | deals993 (x : ExportTests)
  | commission994 (x : CommissionAnalysis)
  deriving Repr, FromJson, ToJson

def exportSaleMethodsPlan : DomesticExportTests → Plan Effect
  | .domestic991 x => ⟨"US:991",taxExemption991 x⟩
  | .status992 x => ⟨"US:992",election992Rows x⟩
  | .deals993 x => ⟨"US:993",export993Rows x⟩
  | .commission994 x => ⟨"US:994",pricing994Rows x⟩

abbrev exportSaleMethodsRule := readPlan exportSaleMethodsPlan
theorem exportSaleMethods_cases (k : String) (q : DomesticExportTests) (v : Judgments Effect) :
    resolve (exportSaleMethodsRule k) q = some v ↔ permits (exportSaleMethodsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
