import TaxLaw.TemporaryMunicipalContributions
import TaxLaw.AssessmentAgencyCuts
import TaxLaw.CountyEducationPreference

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DistrictShiftIntoEducationQuery where
  | tax97z71 (x : MunicipalContribution)
  | tax97z72 (x : DistrictContributionPeriod)
  | tax97z73 (x : DistrictContributionPeriod)
  | tax97z76 (x : VehicleSubstitution)
  | tax97z78 (x : Bool × Nat × Nat)
  | tax97z81 (x : EquityCountyClaim)
  deriving Repr, FromJson, ToJson

def alternativeLocalCutsPlan : DistrictShiftIntoEducationQuery → Plan Effect
  | .tax97z71 x => ⟨"97.71",cityCountyContributions x⟩
  | .tax97z72 x => ⟨"97.72",urgentEnterpriseAllocation x⟩
  | .tax97z73 x => ⟨"97.73",urgentCommunityAllocation x⟩
  | .tax97z76 x => ⟨"97.76",startingVehicleAmounts x⟩
  | .tax97z78 x => ⟨"97.78",fresnoFloodReduction x⟩
  | .tax97z81 x => ⟨"97.81",rankEquity x⟩

abbrev alternativeLocalCutsRule := readPlan alternativeLocalCutsPlan
theorem alternativeLocalCuts_cases (k : String) (q : DistrictShiftIntoEducationQuery) (v : Judgments Effect) :
    resolve (alternativeLocalCutsRule k) q = some v ↔ permits (alternativeLocalCutsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
