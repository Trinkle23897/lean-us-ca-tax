import TaxLaw.DissolutionAndRailroadChains

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PowersOrRail where
  | tax23301 (x : FranchisePowers)
  | tax23302 (x : FranchisePowers)
  | tax23304z1 (x : TaxLaw.CompanyLife.Contract × TaxLaw.CompanyLife.Court)
  | tax23305z1 (x : TaxLaw.CompanyGroupLaw.ApplicationPeriod)
  | tax23305z5 (x : TaxLaw.CompanyGroupLaw.BusinessForm)
  | tax23310 (x : TaxLaw.CompanyGroupLaw.Discontinued)
  | tax23311 (x : TaxLaw.CompanyGroupLaw.Discontinued)
  | tax23361 (x : TaxLaw.CompanyLife.Railroad)
  deriving Repr, FromJson, ToJson

def returnAndPowersPlan : PowersOrRail → Plan Effect
  | .tax23301 x => ⟨"23301",franchiseEnforcement false x⟩
  | .tax23302 x => ⟨"23302",franchiseEnforcement true x⟩
  | .tax23304z1 x => ⟨"23304.1",voidableContracts x⟩
  | .tax23305z1 x => ⟨"23305.1",franchiseRestorationRows x⟩
  | .tax23305z5 x => ⟨"23305.5",franchiseActorRows x⟩
  | .tax23310 x => ⟨"23310",abatedDebtRows false x⟩
  | .tax23311 x => ⟨"23311",abatedDebtRows true x⟩
  | .tax23361 x => ⟨"23361",railChainRows x⟩

abbrev returnAndPowersRule := readPlan returnAndPowersPlan
theorem returnAndPowers_cases (k : String) (q : PowersOrRail) (v : Judgments Effect) :
    resolve (returnAndPowersRule k) q = some v ↔ permits (returnAndPowersRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
