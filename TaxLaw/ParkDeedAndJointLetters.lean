import TaxLaw.ResidentParksAndCotenancy

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ParkDeedAndJointQuery where
  | tax62z1 (x : RealEstateLaw.SiteSale)
  | tax62z2 (x : Replacement.Resale)
  | tax62z3 (x : RealEstateLaw.Coresidents)
  | tax62z5 (x : RealEstateLaw.SiteSale)
  deriving Repr, FromJson, ToJson

def parksAndCoresidentsPlan : ParkDeedAndJointQuery → Plan Effect
  | .tax62z1 x => ⟨"62.1",tenantParkNotice x⟩
  | .tax62z2 x => ⟨"62.2",intermediarySale x⟩
  | .tax62z3 x => ⟨"62.3",cotenantSuccession x⟩
  | .tax62z5 x => ⟨"62.5",tenantMarinaNotice x⟩

abbrev parksAndCoresidentsRule := readPlan parksAndCoresidentsPlan
theorem parksAndCoresidents_cases (k : String) (q : ParkDeedAndJointQuery) (v : Judgments Effect) :
    resolve (parksAndCoresidentsRule k) q = some v ↔ permits (parksAndCoresidentsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
