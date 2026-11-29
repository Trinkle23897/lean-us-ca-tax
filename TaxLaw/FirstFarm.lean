import TaxLaw.FacilityCeiling
namespace TaxLaw.BondLaw
open Lean
structure Parcel where
 selfSpouseOrMinorChildDirectOrIndirectInterest : Bool
 sameGroupParticipatedMaterially : Bool
 area : Nat
 countyMedianFarm : Nat
 disposedInInsolvencyWithDebt108 : Bool
 deriving Repr,FromJson,ToJson
def barsFirst (x : Parcel) :=
 x.selfSpouseOrMinorChildDirectOrIndirectInterest && x.sameGroupParticipatedMaterially &&
 10*x.area≥3*x.countyMedianFarm && !x.disposedInInsolvencyWithDebt108
theorem boundary_counts (x : Parcel) (v : Bool) :
 some (barsFirst x)=some v ↔ (¬v ↔
 ¬x.selfSpouseOrMinorChildDirectOrIndirectInterest ∨ ¬x.sameGroupParticipatedMaterially ∨
 x.disposedInInsolvencyWithDebt108 ∨ 100*x.area<30*x.countyMedianFarm) := by
 simp [barsFirst,ExclusionLaw.sameAnswer v];grind
structure NewFarmer where
 usedOnFarm6420 : Bool
 individualAcquirerPrincipalUserParticipatingMateriallyAndSubstantially : Bool
 historyIncludingSpouseAndMinorChildren : List Parcel
 priorFamilyFinancing : Nat
 proposedFinancing : Nat
 usedDepreciablePersonalPropertyFamilyTotal : Nat
 atFairMarketValue : Bool
 relatedSellerRetainsFinancialInterest : Bool
 deriving Repr,FromJson,ToJson
def beginning2025 (x : NewFarmer) :=
 x.usedOnFarm6420 && x.individualAcquirerPrincipalUserParticipatingMateriallyAndSubstantially &&
 !x.historyIncludingSpouseAndMinorChildren.any barsFirst &&
 x.priorFamilyFinancing+x.proposedFinancing≤667500
def beginningFinance (x : NewFarmer) :=
 (beginning2025 x,beginning2025 x && x.usedDepreciablePersonalPropertyFamilyTotal≤62500,
  beginning2025 x && x.atFairMarketValue && !x.relatedSellerRetainsFinancialInterest)
theorem land_equipment_and_seller (x : NewFarmer) (v : Bool × Bool × Bool) :
 some (beginningFinance x)=some v ↔
 (v.1 ↔ x.usedOnFarm6420 ∧ x.individualAcquirerPrincipalUserParticipatingMateriallyAndSubstantially ∧
   (∀ s∈x.historyIncludingSpouseAndMinorChildren, ¬barsFirst s) ∧
   x.priorFamilyFinancing+x.proposedFinancing≤667500) ∧
 (v.2.1 ↔ v.1 ∧ x.usedDepreciablePersonalPropertyFamilyTotal≤62500) ∧
 (v.2.2 ↔ v.1 ∧ x.atFairMarketValue ∧ ¬x.relatedSellerRetainsFinancialInterest) := by
 rcases v with ⟨a,b,c⟩
 simp [beginningFinance,beginning2025,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,
    ExclusionLaw.sameAnswer c];grind
def farmIncrease (x : Nat × Nat) :=
 if x.1≤2008 then 450000 else 100*((4500*(1000000+x.2)+500000)/1000000)
theorem round_to_hundred (x : Nat × Nat) (v : Nat) :
 some (farmIncrease x)=some v ↔ v%100=0 ∧
 (if x.1>2008 then v/100=(4500*(1000000+x.2)+500000)/1000000 else v=450000) := by
 simp [farmIncrease];grind
structure AirportLand where
 governmentOrIssuerAcquired : Bool
 airportCommutingRailDockOrWharf : Bool
 forAbatementWetlandsOrSpecifiedFutureUse : Bool
 otherSignificantUse : Bool
 amount : Nat
 deriving Repr,FromJson,ToJson
def countedLand (x : AirportLand) :=
 if x.governmentOrIssuerAcquired && x.airportCommutingRailDockOrWharf &&
   x.forAbatementWetlandsOrSpecifiedFutureUse && !x.otherSignificantUse then 0 else x.amount
theorem excluded_transit_land (x : AirportLand) (v : Nat) :
 some (countedLand x)=some v ↔
 if x.otherSignificantUse ∨ ¬x.governmentOrIssuerAcquired ∨ ¬x.airportCommutingRailDockOrWharf ∨
   ¬x.forAbatementWetlandsOrSpecifiedFutureUse then v=x.amount else v=0 := by
 simp [countedLand];grind
def orchard (area : Nat) : NewFarmer :=
 ⟨true,true,[⟨true,true,area,100,false⟩],67500,600000,62500,true,false⟩
end TaxLaw.BondLaw
