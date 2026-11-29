import TaxLaw.AreaIncome
namespace TaxLaw.FinancingLaw
open Lean Issue
structure AreaDesignation where
 lastDecennialFamilies : Nat
 incomesUpTo80PctOfStateMedian : Nat
 designatedByStateAsChronic : Bool
 treasuryApproved : Bool
 hudApproved : Bool
 deriving Repr,ToJson,FromJson
def targeted (x : AreaDesignation) : Option Bool :=
 if x.designatedByStateAsChronic && x.treasuryApproved && x.hudApproved then some true
 else if x.lastDecennialFamilies=0 || x.incomesUpTo80PctOfStateMedian>x.lastDecennialFamilies then none
 else some (decide (10*x.incomesUpTo80PctOfStateMedian≥7*x.lastDecennialFamilies))
theorem economics_or_census (x : AreaDesignation) (v : Bool) :
 targeted x=some v ↔
 (v=true ∧ x.designatedByStateAsChronic ∧ x.treasuryApproved ∧ x.hudApproved) ∨
 (¬(x.designatedByStateAsChronic ∧ x.treasuryApproved ∧ x.hudApproved) ∧
  0<x.lastDecennialFamilies ∧ x.incomesUpTo80PctOfStateMedian≤x.lastDecennialFamilies ∧
  (v ↔ 10*x.incomesUpTo80PctOfStateMedian≥7*x.lastDecennialFamilies)) := by
 simp [targeted];grind

structure Buildings where
 units : Nat
 ownerOccupiesUnit : Bool
 fiveFullYearsBeforeMortgage : Bool
 targeted : Bool
 passesTargetIncome : Bool
 issuerJurisdiction : Bool
 reasonablyExpectPrincipalUse : Bool
 deriving Repr,ToJson,FromJson
-- Applies to (c), not the preceding-three-year average under (h)(2).
def suitable (x : Buildings) :=
 x.issuerJurisdiction && x.reasonablyExpectPrincipalUse &&
 (x.units==1 || (x.ownerOccupiesUnit && 2≤x.units && x.units≤4 &&
    (x.fiveFullYearsBeforeMortgage || (x.units==2 && x.targeted && x.passesTargetIncome))))
theorem targeted_duplex (x : Buildings) (v : Bool) :
 some (suitable x)=some v ↔ (v ↔
 x.issuerJurisdiction ∧ x.reasonablyExpectPrincipalUse ∧
 (x.units=1 ∨ (x.ownerOccupiesUnit ∧
    ((x.fiveFullYearsBeforeMortgage ∧ x.units∈[2,3,4]) ∨
     (x.units=2 ∧ x.targeted ∧ x.passesTargetIncome))))) := by
 simp [suitable,ExclusionLaw.sameAnswer v];grind
structure Availability where
 devotedToOwnerFinancing : Nat
 madeAvailableWithDiligenceForOneYear : Nat
 threePriorCalendarYearsSingleFamilyMortgages : Nat
 deriving Repr,ToJson,FromJson
def reservedForTarget (x : Availability) : Bool :=
 15*x.madeAvailableWithDiligenceForOneYear ≥
 min (3*x.devotedToOwnerFinancing) (2*x.threePriorCalendarYearsSingleFamilyMortgages)
theorem average_caps_target (x : Availability) (v : Bool) :
 some (reservedForTarget x)=some v ↔ (v ↔
 5*x.madeAvailableWithDiligenceForOneYear≥x.devotedToOwnerFinancing ∨
 15*x.madeAvailableWithDiligenceForOneYear≥2*x.threePriorCalendarYearsSingleFamilyMortgages) := by
 simp [reservedForTarget,ExclusionLaw.sameAnswer v];grind
structure Ownership where
 presentInterestInOtherPrincipalResidenceLastThreeYears : Bool
 financedTarget : Bool
 qualifiedImprovement : Bool
 qualifiedRehabilitationLoan : Bool
 qualifyingDeedAndConstruction : Bool
 issuedAfter20061220 : Bool
 veteranTitle38 : Bool
 previouslyUsedVeteranException : Bool
 deriving Repr,ToJson,FromJson
def countsAsFirst (x : Ownership) :=
 !x.presentInterestInOtherPrincipalResidenceLastThreeYears || x.financedTarget ||
 x.qualifiedImprovement || x.qualifiedRehabilitationLoan || x.qualifyingDeedAndConstruction ||
 (x.issuedAfter20061220 && x.veteranTitle38 && !x.previouslyUsedVeteranException)
theorem counted_despite_ownership (x : Ownership) (v : Bool) :
 some (countsAsFirst x)=some v ↔ (v ↔
 (x.presentInterestInOtherPrincipalResidenceLastThreeYears →
 x.financedTarget ∨ x.qualifiedImprovement ∨ x.qualifiedRehabilitationLoan ∨
 x.qualifyingDeedAndConstruction ∨ (x.issuedAfter20061220 ∧ x.veteranTitle38 ∧ ¬x.previouslyUsedVeteranException))) := by
 simp [countsAsFirst,ExclusionLaw.sameAnswer v];grind

structure Improvements where
 financing : Nat
 worksOnExistingResidenceByOwner : Bool
 onlyBasicLivabilityOrEnergyEfficiency : Bool
 deriving Repr,ToJson,FromJson
def smallUpgrade (x : Improvements) :=
 x.financing≤15000 && x.worksOnExistingResidenceByOwner && x.onlyBasicLivabilityOrEnergyEfficiency
theorem owner_upgrade (x : Improvements) (v : Bool) :
 some (smallUpgrade x)=some v ↔ (v ↔
 x.financing≤15000 ∧ x.worksOnExistingResidenceByOwner ∧ x.onlyBasicLivabilityOrEnergyEfficiency) := by
 simp [smallUpgrade,ExclusionLaw.sameAnswer v];grind
structure Rehabilitation where
 yearsFirstUseToWork : Nat
 externalWalls : Nat
 retainedExternal : Nat
 retainedTotal : Nat
 internalFrame : Nat
 retainedFrame : Nat
 expense : Nat
 basisOnLaterOfCompletionOrAcquisition : Nat
 firstOccupantFinancedWorkOrAcquisition : Bool
 deriving Repr,ToJson,FromJson
def substantial (x : Rehabilitation) :=
 x.yearsFirstUseToWork≥20 && x.retainedExternal≤x.retainedTotal &&
 percentAtLeast 50 x.retainedExternal x.externalWalls &&
 percentAtLeast 75 x.retainedTotal x.externalWalls &&
 percentAtLeast 75 x.retainedFrame x.internalFrame &&
 4*x.expense ≥ x.basisOnLaterOfCompletionOrAcquisition
def qualifiedRepairs (x : Rehabilitation) :=
 (substantial x, substantial x && x.firstOccupantFinancedWorkOrAcquisition)
theorem work_and_first_resident (x : Rehabilitation) (v : Bool × Bool) :
 some (qualifiedRepairs x)=some v ↔
 (v.1 ↔ 20≤x.yearsFirstUseToWork ∧ 0<x.externalWalls ∧ 0<x.internalFrame ∧
  x.retainedExternal≤x.retainedTotal ∧ x.retainedTotal≤x.externalWalls ∧
  x.retainedFrame≤x.internalFrame ∧ 2*x.retainedExternal≥x.externalWalls ∧
  4*x.retainedTotal≥3*x.externalWalls ∧ 4*x.retainedFrame≥3*x.internalFrame ∧
  4*x.expense≥x.basisOnLaterOfCompletionOrAcquisition) ∧
 (v.2 ↔ v.1 ∧ x.firstOccupantFinancedWorkOrAcquisition) := by
 rcases v with ⟨a,b⟩
 simp [qualifiedRepairs,substantial,percentAtLeast,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b]
 grind (splits := 24)
end TaxLaw.FinancingLaw
