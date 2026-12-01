import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.CorporateTransferRoutes
import TaxLaw.TransferClosesYear

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Acquisition

open CorporateEarningsLaw (TransferStructure verified368 losesReorganization plan368 route368)
open CompanyGroupLaw (AskedForm federalForm)

def companyForm (x : TransferStructure × Reorg.Kind) := route368 x.1 x.2

def FollowsSection368 (x : TransferStructure × Reorg.Kind) (answer : Bool) :=
  let t := x.1
  verified368 t ∧ ∃ affected, losesReorganization t.portfolio x.2 = some affected ∧
     let p := plan368 t x.2 affected
     p.valueForVotingStockCountingAssumptionsAsMoney ≤ p.allPropertyValue ∧
     (answer = true ↔ federalForm ⟨x.2,p,t.test == .downstream,t.test == .excessDebt⟩)

theorem seven_routes (x : TransferStructure × Reorg.Kind) (b : Bool) :
    companyForm x = some b ↔ FollowsSection368 x b := by
  cases h:verified368 x.1 <;> simp [FollowsSection368,companyForm,route368,guard,h,Option.bind_eq_some_iff,
    CompanyGroupLaw.borrowed_definition]

def organization := established "核实投资公司分类、承债、表决权、控制及资产价值"
   seven_routes (CorporateEarningsLaw.controlOverlap 5000, .controlledD)

theorem one_dollar_at_boundary :
    companyForm (CorporateEarningsLaw.cashC 1 199999,.assetsC) = some true ∧
    companyForm (CorporateEarningsLaw.cashC 1 200000,.assetsC) = some false :=
  CorporateEarningsLaw.tiny_boot_changes_lien_treatment.2.2

end Acquisition
end TaxLaw.CheckCorporate
