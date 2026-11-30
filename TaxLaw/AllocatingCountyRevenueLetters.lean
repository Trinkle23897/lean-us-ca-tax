import TaxLaw.CountyAgencyShares
import TaxLaw.IncrementAndCountyCash

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AllocatingCountyRevenueQuery where
  | tax95 (x : RevenueJurisdiction)
  | tax95z2 (x : EarlierCountyCharge)
  | tax95z3 (x : AdministrationAmounts)
  | tax96 (x : OpeningShares)
  | tax96z1 (x : PriorAreaMethod)
  | tax96z2 (x : CollectionWeights)
  | tax96z5 (x : AreaIncrement)
  deriving Repr, FromJson, ToJson

def agencyGrowthAndReceiptsPlan : AllocatingCountyRevenueQuery → Plan Effect
  | .tax95 x => ⟨"95",allocationsVocabulary x⟩
  | .tax95z2 x => ⟨"95.2",foundingAdmin x⟩
  | .tax95z3 x => ⟨"95.3",modernAdmin x⟩
  | .tax96 x => ⟨"96",incomingPropertyShares x⟩
  | .tax96z1 x => ⟨"96.1",priorMethodReview x⟩
  | .tax96z2 x => ⟨"96.2",factorReceipts x⟩
  | .tax96z5 x => ⟨"96.5",propertyGrowth x⟩

abbrev agencyGrowthAndReceiptsRule := readPlan agencyGrowthAndReceiptsPlan
theorem agencyGrowthAndReceipts_cases (k : String) (q : AllocatingCountyRevenueQuery) (v : Judgments Effect) :
    resolve (agencyGrowthAndReceiptsRule k) q = some v ↔ permits (agencyGrowthAndReceiptsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
