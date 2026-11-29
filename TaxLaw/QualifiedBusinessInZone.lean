import TaxLaw.ManagerOnTwoReturns
import TaxLaw.ZoneFinding
namespace TaxLaw.StockExclusionLaw
open Lean
open Conditional (Tenant Sector SiteFacts Financial TenantResult)
open Elections (Enterprise)

def sector (q : Sector) := if Conditional.measured q then some (Conditional.eligibleTrade q) else none
theorem disqualifying_sector (q : Sector) (v : Bool) :
 sector q=some v ↔ Conditional.measured q ∧
 (v=true ↔ Conditional.rentalTest q.kind ∧ ¬q.predominantlyIntangiblesForSaleOrLicense ∧
    ¬q.facility144c6B ∧ ∀ b,q.principalFarmingAggregated=some b →
        max b.unadjusted b.fairMarket+b.leased≤500000) := by
 have t:=Conditional.sector_exclusions q
 cases v <;>simp [sector] <;>grind

def workingHere : Financial → Prop
 | .workingCash => True
 | .debt m w r=>r∨(w∧m≤18)
 | _ =>False
theorem reserves_or_receivable (q : Financial) (v : Bool) :
 some (Conditional.nonqualified q)=some v ↔ (v=false ↔ workingHere q) := by
 cases q <;>cases v <;>simp [Conditional.nonqualified,workingHere] <;>grind

def chosen (q : Tenant) :=
 if Conditional.extendedSite q.land then q.treatingBothParcelsAsInside else some q.basic
def zoneEntity (q : Tenant) :=
 (Conditional.tenantTest q).toOption.map TenantResult.zoneBusiness1397C
def InZone (e : Enterprise) :=
 e.corporationOrPartnershipActiveEligibleTradesInZone ∧
  e.activeGross.valid ∧ 2*e.activeGross.owned≥e.activeGross.total ∧
  e.substantialPropertyServicesIntangibles ∧ e.zoneEmployees.valid ∧
  100*e.zoneEmployees.owned≥35*e.zoneEmployees.total ∧
  20*e.collectiblesNotInventory<e.averageBasis ∧ 20*e.disqualifiedFinancial<e.averageBasis
theorem checked_site (q : Tenant) (r : TenantResult) (h : Conditional.tenantTest q=.ok r) :
 ∃ s,chosen q=some s ∧ (r.zoneBusiness1397C=true ↔ InZone (Conditional.prepare q s)) := by
 unfold Conditional.tenantTest at h
 by_cases y:Conditional.extendedSite q.land
 · cases k:q.treatingBothParcelsAsInside <;>simp only [y,↓reduceIte, k,Bind.bind,Except.bind] at h
   · cases h
   rename_i s
   split at h
   · cases h
   cases h
   exact ⟨s,by simp [chosen,y,k],Conditional.zone_requirements _⟩
 · simp only [ite_eq_right y,Bind.bind,Except.bind] at h
   split at h
   · cases h
   cases h
   exact ⟨q.basic,by simp [chosen,y],Conditional.zone_requirements _⟩

theorem all_zone_inputs (q : Tenant) (v : Bool) :
 zoneEntity q=some v ↔ (Conditional.tenantTest q).toOption.isSome ∧
   ∃ s,chosen q=some s ∧ (v=true ↔ InZone (Conditional.prepare q s)) := by
 unfold zoneEntity
 cases k:Conditional.tenantTest q
 · simp [Except.toOption]
 rename_i r
 obtain ⟨s,h,t⟩:=checked_site q r k
 simp [h,Except.toOption];grind
def zoneCorporation : Tenant :=
 { Conditional.leasedBuilding false with sectors:=[⟨.ordinary,false,false,none⟩] }
end TaxLaw.StockExclusionLaw
