import TaxLaw.CorporateRiskActivity
import TaxLaw.CompanyChecks
namespace TaxLaw.BarrierLaw
open Lean
open Passive
-- Domestic closely held (last half under modified §544),
-- service or ordinary stand-alone C corporation. One continuing
-- rental loss, *not* equipment leasing. Separate tests for
-- §465(c)(7), §469(h)(4) and §469(e)(2). No portfolio items.
structure Office where
 close465 : Bool
 personalHolding : Bool
 service465 : Bool
 service469 : Bool
 staffing : Employment
 materialShareBP : Nat
 materialRealtyReceipts : Nat
 totalReceipts : Nat
 currentRentalLoss : Nat
 unprotectedRiskAtClose : Nat
 activeNetIncome : Nat
 allClassificationsConfirmed : Bool
 deriving Repr,FromJson,ToJson
structure CUses where
 heldForRisk : Nat
 heldForPassive : Nat
 treatedAsPassive : Bool
 deduct : Nat
 deriving Repr,DecidableEq,ToJson
def officeData (x : Office) :=
 x.allClassificationsConfirmed && 0<x.totalReceipts &&
 x.materialRealtyReceipts≤x.totalReceipts && x.materialShareBP≤10000 &&
 x.staffing.disallowedOwnerFamilyCompensation≤x.staffing.direct162and404 && !x.staffing.equipmentLeasing
def riskApplies (x : Office) :=
 corporateRestriction x.close465 x.personalHolding x.service465 false (staff x.staffing)
def passiveOffice (ca : Bool) (x : Office) :=
 (x.close465 || x.service469) &&
 !(corporateRealty ca x.close465 x.materialRealtyReceipts x.totalReceipts &&
      corporateParticipation x.close465 x.service469 x.materialShareBP (staff x.staffing))
def useAtOffice (ca : Bool) (x : Office) : Option CUses :=
 let gross:=x.currentRentalLoss
 let openLoss:=if riskApplies x then min gross x.unprotectedRiskAtClose else gross
 let passive:=passiveOffice ca x
 let allowed:=if passive then corporateLossUsed x.close465 x.service469 x.activeNetIncome openLoss
   else openLoss
 if officeData x then some ⟨gross-openLoss,openLoss-allowed,passive,allowed⟩ else none
def CompanyLimits (ca : Bool) (x : Office) (v : CUses) :=
 officeData x ∧ v.deduct+v.heldForPassive+v.heldForRisk=x.currentRentalLoss ∧
 v.heldForRisk=(if riskApplies x then x.currentRentalLoss-x.unprotectedRiskAtClose else 0) ∧
 v.treatedAsPassive=passiveOffice ca x ∧
 (if v.treatedAsPassive then
   if x.close465 ∧ ¬x.service469 then v.deduct=min (x.currentRentalLoss-v.heldForRisk) x.activeNetIncome
   else v.deduct=0
 else v.heldForPassive=0)
theorem corporation_tiers (ca : Bool) (x : Office) (v : CUses) :
 useAtOffice ca x=some v ↔ CompanyLimits ca x v:=by
 cases v
 simp [useAtOffice,CompanyLimits,corporateLossUsed]
 grind
theorem employee_company (x : Office) (v : CUses)
 (service : x.service469) (ok : useAtOffice true x=some v) :
 v.deduct=0 ∧ v.heldForPassive+v.heldForRisk=x.currentRentalLoss:=by
 have p:passiveOffice true x=true:=by simp [passiveOffice,corporateRealty,service]
 have r:=(corporation_tiers ..).mp ok
 simp [CompanyLimits,p,service] at r;grind
def propertyManagement (receipts : Nat) : Office :=
 ⟨true,false,true,true,{jobSite 22000 with ordinaryGross:=100000},5200,receipts,1000000,70000,50000,300000,true⟩
end TaxLaw.BarrierLaw
