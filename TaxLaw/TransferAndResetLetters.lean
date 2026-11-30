import TaxLaw.ControlJointAndBenefitTransfers

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TransferAndResetQuery where
  | tax61 (x : DeedAnalysis)
  | tax62 (x : Title.NoChange)
  | tax63 (x : Title.Spousal)
  | tax64 (x : RealEstateLaw.Holdings)
  | tax64z1 (x : Title.Solar)
  | tax65 (x : Title.JointEvent × Bool)
  | tax65z1 (x : RealEstateLaw.Deeds)
  | tax66 (x : Title.PlanAction × Bool)
  deriving Repr, FromJson, ToJson

def ownersEntitiesAndLeasesPlan : TransferAndResetQuery → Plan Effect
  | .tax61 x => ⟨"61",specificDeedChange x⟩
  | .tax62 x => ⟨"62",retainedTitleRows x⟩
  | .tax63 x => ⟨"63",pairedTitleTransfers x⟩
  | .tax64 x => ⟨"64",changedEntityAssets x⟩
  | .tax64z1 x => ⟨"64.1",solarTransferPortion x⟩
  | .tax65 x => ⟨"65",distributionAmongJointTenants x⟩
  | .tax65z1 x => ⟨"65.1",smallTransferredInterests x⟩
  | .tax66 x => ⟨"66",erisaParcelChange x⟩

abbrev ownersEntitiesAndLeasesRule := readPlan ownersEntitiesAndLeasesPlan
theorem ownersEntitiesAndLeases_cases (k : String) (q : TransferAndResetQuery) (v : Judgments Effect) :
    resolve (ownersEntitiesAndLeasesRule k) q = some v ↔ permits (ownersEntitiesAndLeasesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
