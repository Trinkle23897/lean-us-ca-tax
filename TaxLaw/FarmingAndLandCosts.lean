import TaxLaw.TimberAndRestoration
namespace TaxLaw.ExpenseLaw
open Lean
open Improvement (Farming Fertilizer)
deriving instance Repr, ToJson, FromJson for Farming, Fertilizer

/-- Farming includes crops and livestock. Fertilizer describes
    otherwise capitalizable purchase and application of material
    enriching, neutralizing or conditioning the land. -/
structure ConditionLand where
 facts : Fertilizer
 prescribedFilingByExtendedReturnDate : Bool
 revokedWithConsent : Bool
 deriving Repr, ToJson, FromJson

def tillage (x : ConditionLand) :=
  let s := x.facts
  if s.elected && x.prescribedFilingByExtendedReturnDate && !x.revokedWithConsent &&
       s.businessOfFarming && s.taxpayerOrTenantUsedInFarmingBeforeOrWhenIncurred
  then s.qualifyingMaterialAndApplicationCost else 0

def FarmingElection (x : ConditionLand) :=
   x.facts.elected ∧ x.facts.businessOfFarming ∧
   x.facts.taxpayerOrTenantUsedInFarmingBeforeOrWhenIncurred ∧
   x.prescribedFilingByExtendedReturnDate ∧ ¬x.revokedWithConsent

theorem elected_before_deadline (x : ConditionLand) (v : Nat) :
   some (tillage x)=some v ↔
    (FarmingElection x ∧ v=x.facts.qualifyingMaterialAndApplicationCost ∨
     ¬FarmingElection x ∧ v=0) := by simp [FarmingElection,tillage];grind

/-- Newly paid ordinary soil or conservation costs. Carry from
    previous years already qualifies. A state plan counts only
    in the absence of an approved federal or recovery plan. -/
structure ActionOnLand where
  farmElectionLandAndCostEligible : Bool
  compliesWithUSPlan : Option Bool
  compliesWithComparableStatePlan : Bool
  wetsDrainedOrFilledOrCenterPivot : Bool
  newCosts : Nat
  carry : Nat
  grossFromFarming : Nat
  deriving Repr, ToJson, FromJson

def qualifyingPlan (s : ActionOnLand) :=
 s.farmElectionLandAndCostEligible && !s.wetsDrainedOrFilledOrCenterPivot &&
   s.compliesWithUSPlan.getD s.compliesWithComparableStatePlan

def soilWork (s : ActionOnLand) :=
 Improvement.soil ⟨true,if qualifyingPlan s then s.newCosts else 0,s.carry,s.grossFromFarming⟩

def Conservation (s : ActionOnLand) :=
 s.farmElectionLandAndCostEligible ∧ ¬s.wetsDrainedOrFilledOrCenterPivot ∧
    (s.compliesWithUSPlan=some true ∨ s.compliesWithUSPlan=none ∧ s.compliesWithComparableStatePlan)

theorem allow_then_limit (s : ActionOnLand) (p : Nat × Nat) :
   some (soilWork s)=some p ↔
    (Conservation s → p.1+p.2=s.carry+s.newCosts) ∧
    (¬Conservation s → p.1+p.2=s.carry) ∧
    4*p.1≤s.grossFromFarming ∧ (p.2>0 → 4*(p.1+1)>s.grossFromFarming) := by
  have plan : qualifyingPlan s ↔ Conservation s := by
    cases h : s.compliesWithUSPlan <;> simp [qualifyingPlan,Conservation,h] <;> grind
  obtain ⟨a,b⟩ := p
  simp [soilWork,Improvement.soil,←plan];grind

def liming (timely : Bool) : ConditionLand := ⟨⟨true,true,true,12000⟩,timely,false⟩
def conserve (federal : Option Bool) : ActionOnLand :=
   ⟨true,federal,true,false,30000,2000,120000⟩
end TaxLaw.ExpenseLaw
