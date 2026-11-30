import TaxLaw.ExtractivePaymentsAndHarvest
import TaxLaw.PairedCoalTax

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ResourceRightsIssues where
  | property614 (x : MineralPair)
  | forestry631 (x : ResourceSale)
  | production636 (x : RetainedPayment)
  | shelf638 (x : NationalShelf)
  | resident17681 (x : Extraction.Deposit)
  | mine24831 (x : Extraction.Deposit)
  deriving Repr, FromJson, ToJson

def resourcePairsPlan : ResourceRightsIssues → Plan Effect
  | .property614 x => ⟨"US:614",groupingRows x⟩
  | .forestry631 x => ⟨"US:631",salesOfResources x⟩
  | .production636 x => ⟨"US:636",retainedPaymentRows x⟩
  | .shelf638 x => ⟨"US:638",shelfBoundaryRows x⟩
  | .resident17681 x => ⟨"17681",stateMineralRows true x⟩
  | .mine24831 x => ⟨"24831",stateMineralRows false x⟩

abbrev resourcePairsRule := readPlan resourcePairsPlan
theorem resourcePairs_cases (k : String) (q : ResourceRightsIssues) (v : Judgments Effect) :
    resolve (resourcePairsRule k) q = some v ↔ permits (resourcePairsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
