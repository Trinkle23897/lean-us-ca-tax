import TaxLaw.ConduitStartupAndAssets

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive MortgageInstrumentsQuery where
  | code860A (x : TaxLaw.EntityIncomeLaw.PoolStatus)
  | code860B (x : TaxLaw.Funds.Regular)
  | code860C (x : TaxLaw.Funds.Stake)
  | code860D (x : TaxLaw.EntityIncomeLaw.PoolStatus)
  | code860E (x : ResidualBarrier)
  | code860F (x : MortgageLiquidation)
  | code860G (x : MortgageDefinitions)
  deriving Repr, FromJson, ToJson

def mortgageInterestsAndLeviesPlan : MortgageInstrumentsQuery → Plan Effect
  | .code860A x => ⟨"US:860A",mortgageHolderRoute x⟩
  | .code860B x => ⟨"US:860B",regularMortgageNote x⟩
  | .code860C x => ⟨"US:860C",residualMortgageNote x⟩
  | .code860D x => ⟨"US:860D",continuingMortgageElection x⟩
  | .code860E x => ⟨"US:860E",residualTaxLimits x⟩
  | .code860F x => ⟨"US:860F",transferToMortgageTrust x⟩
  | .code860G x => ⟨"US:860G",conduitInstruments x⟩

abbrev mortgageInterestsAndLeviesRule := readPlan mortgageInterestsAndLeviesPlan
theorem mortgageInterestsAndLevies_cases (k : String) (q : MortgageInstrumentsQuery) (v : Judgments Effect) :
    resolve (mortgageInterestsAndLeviesRule k) q = some v ↔ permits (mortgageInterestsAndLeviesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
