import TaxLaw.ElectionToOffsetCoupon
import TaxLaw.StateCapitalCostChoices
import TaxLaw.CooperativeCostsCalifornia
import TaxLaw.CompanyAccessImprovements

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalOutlayChoice where
  | tax24360 (x : CallableIssue)
  | tax24361 (x : CallableIssue)
  | tax24362 (x : CallableIssue)
  | tax24363z5 (x : CallableIssue)
  | tax24365 (x : ExpenseLaw.Experiment)
  | tax24368z1 (x : (CompanyGroupLaw.LeasePeriod × Bool))
  | tax17279z4 (x : Improvement.Cleanup)
  | tax24369z4 (x : Improvement.Cleanup)
  | tax24372z3 (x : ExpenseLaw.FacilityMonth)
  | tax24372z5 (x : Improvement.Timber)
  | tax24377 (x : ExpenseLaw.ConditionLand)
  | tax24382 (x : Dwelling.Stock)
  | tax24383 (x : SafeExit)
  | tax24404 (x : CompanyGroupLaw.Producer)
  | tax24405 (x : CompanyGroupLaw.OtherMutual)
  | tax24406 (x : CompanyGroupLaw.Store)
  | tax24406z5 (x : CompanyGroupLaw.Store)
  | tax24414 (x : CompanyGroupLaw.StartupFacts)
  | tax17278 (x : IndemnityCost)
  | tax24415 (x : IndemnityCost)
  deriving Repr, FromJson, ToJson

def corporateOutlayChoicesPlan : LocalOutlayChoice → Plan Effect
  | .tax24360 x => ⟨"24360",bondAllowanceRows x⟩
  | .tax24361 x => ⟨"24361",bondAmountRows x⟩
  | .tax24362 x => ⟨"24362",couponElectionRows x⟩
  | .tax24363z5 x => ⟨"24363.5",interestNetRows x⟩
  | .tax24365 x => ⟨"24365",localResearchRows x⟩
  | .tax24368z1 x => ⟨"24368.1",affiliateTermRows x⟩
  | .tax17279z4 x => ⟨"17279.4",cleanupCostRows false x⟩
  | .tax24369z4 x => ⟨"24369.4",cleanupCostRows true x⟩
  | .tax24372z3 x => ⟨"24372.3",pollutionCostRows x⟩
  | .tax24372z5 x => ⟨"24372.5",timberCostRows x⟩
  | .tax24377 x => ⟨"24377",fertilizerCostRows x⟩
  | .tax24382 x => ⟨"24382",cooperativeUnitRows x⟩
  | .tax24383 x => ⟨"24383",accessRows x⟩
  | .tax24404 x => ⟨"24404",farmerAssociations x⟩
  | .tax24405 x => ⟨"24405",otherAssociations x⟩
  | .tax24406 x => ⟨"24406",storeDistributionRows false x⟩
  | .tax24406z5 x => ⟨"24406.5",storeDistributionRows true x⟩
  | .tax24414 x => ⟨"24414",openingExpenseRows x⟩
  | .tax17278 x => ⟨"17278",indemnityRows false x⟩
  | .tax24415 x => ⟨"24415",indemnityRows true x⟩

abbrev corporateOutlayChoicesRule := readPlan corporateOutlayChoicesPlan
theorem corporateOutlayChoices_cases (k : String) (q : LocalOutlayChoice) (v : Judgments Effect) :
    resolve (corporateOutlayChoicesRule k) q = some v ↔ permits (corporateOutlayChoicesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
