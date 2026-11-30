import TaxLaw.CapitalDeductionsOnStateBooks
import TaxLaw.CostsOfCitedProperties

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CostsUnderStateRestrictions where
  | tax24422 (x : Overhead.CapitalOutlay)
  | tax24422z3 (x : UniformMethodCA)
  | tax17563z51 (x : UniformMethodCA)
  | tax17282 (x : CostsAfterJudgment)
  | tax24436z1 (x : CostsAfterJudgment)
  | tax17274 (x : CitedCosts)
  | tax24436z5 (x : CitedCosts)
  | tax24440 (x : ClinicalAndResearchCA)
  | tax24442 (x : Overhead.Site)
  | tax17299z9 (x : CitedCosts)
  | tax24448 (x : CitedCosts)
  deriving Repr, FromJson, ToJson

def stateDisallowedItemsPlan : CostsUnderStateRestrictions → Plan Effect
  | .tax24422 x => ⟨"24422",exceptionForCapitalRows x⟩
  | .tax24422z3 x => ⟨"24422.3",uniformBooksRows x⟩
  | .tax17563z51 x => ⟨"17563.51",adjustedMethods x⟩
  | .tax17282 x => ⟨"17282",costsAfterConviction x⟩
  | .tax24436z1 x => ⟨"24436.1",costsAfterConviction x⟩
  | .tax17274 x => ⟨"17274",housingCostsRows false x⟩
  | .tax24436z5 x => ⟨"24436.5",housingCostsRows true x⟩
  | .tax24440 x => ⟨"24440",avoidResearchOverlap x⟩
  | .tax24442 x => ⟨"24442",razedSiteRows x⟩
  | .tax17299z9 x => ⟨"17299.9",unfiledCostsRows false x⟩
  | .tax24448 x => ⟨"24448",unfiledCostsRows true x⟩

abbrev stateDisallowedItemsRule := readPlan stateDisallowedItemsPlan
theorem stateDisallowedItems_cases (k : String) (q : CostsUnderStateRestrictions) (v : Judgments Effect) :
    resolve (stateDisallowedItemsRule k) q = some v ↔ permits (stateDisallowedItemsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
