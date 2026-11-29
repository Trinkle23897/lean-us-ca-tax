import TaxLaw.TargetedHome
namespace TaxLaw.FinancingLaw
open Lean
structure Deed where
 principalHomeOnLandPossessedUnderSellerFinancedContract : Bool
 noTitleUntilFullyPaid : Bool
 forfeitureOnlyRemedy : Bool
 familyIncome : Nat
 applicableMedian : Nat
 deriving Repr,ToJson,FromJson
def deedExceptions (x : Deed) :=
 x.principalHomeOnLandPossessedUnderSellerFinancedContract && x.noTitleUntilFullyPaid &&
 x.forfeitureOnlyRemedy && 2*x.familyIncome≤x.applicableMedian
theorem contract_outside_mortgages (x : Deed) (v : Bool) :
 some (deedExceptions x)=some v ↔ (v ↔ x.principalHomeOnLandPossessedUnderSellerFinancedContract ∧
 x.noTitleUntilFullyPaid ∧ x.forfeitureOnlyRemedy ∧ x.familyIncome≤x.applicableMedian/2) := by
 simp [deedExceptions,ExclusionLaw.sameAnswer v];grind

structure Secondary where
 governmentGrantOrNonfirstMortgage : Bool
 nineYearsResaleToQualifiedBuyerAndBelowFullGainIndex : Bool
 deferredOrReducedInterestPlusPublicAppreciationShare : Bool
 financedThroughExemptPrivateBond : Bool
 provided : Nat
 deriving Repr,ToJson,FromJson
def governmentCut (x : Secondary × Bool) :=
 let q:=x.1
 if x.2 && q.governmentGrantOrNonfirstMortgage && !q.financedThroughExemptPrivateBond &&
   (q.nineYearsResaleToQualifiedBuyerAndBelowFullGainIndex || q.deferredOrReducedInterestPlusPublicAppreciationShare)
 then (true,q.provided) else (false,0)
theorem outside_recapture (x : Secondary × Bool) (v : Bool × Nat) :
 some (governmentCut x)=some v ↔
 (v.1 ↔ x.2 ∧ x.1.governmentGrantOrNonfirstMortgage ∧ ¬x.1.financedThroughExemptPrivateBond ∧
  (x.1.nineYearsResaleToQualifiedBuyerAndBelowFullGainIndex ∨
   x.1.deferredOrReducedInterestPlusPublicAppreciationShare)) ∧
 (v.1 → v.2=x.1.provided) ∧ (¬v.1 → v.2=0) := by
 cases v; simp [governmentCut];grind

structure Cost where
 completedUnitGross : Nat
 includedOrdinaryReasonableClosingAndFinancing : Nat
 includedFamilyWork : Nat
 includedLandOwnedTwoYearsBeforeConstruction : Nat
 qualifiesUnderDeedProvision : Bool
 additionalQualifiedRehabExpense : Nat
 government : Secondary
 deriving Repr,ToJson,FromJson
def alreadyIncluded (x : Cost) :=
 x.includedOrdinaryReasonableClosingAndFinancing+x.includedFamilyWork+
   (if x.qualifiesUnderDeedProvision then 0 else x.includedLandOwnedTwoYearsBeforeConstruction)
def price143 (x : Cost × Bool) : Option Nat :=
 let y:=x.1
 let gross:=y.completedUnitGross+y.additionalQualifiedRehabExpense
 let cut:=alreadyIncluded y+(governmentCut (y.government,x.2)).2
 if y.completedUnitGross<alreadyIncluded y || gross<cut then none else some (gross-cut)
theorem net_cost (x : Cost × Bool) (v : Nat) :
 price143 x=some v ↔ x.1.completedUnitGross≥alreadyIncluded x.1 ∧
 v+alreadyIncluded x.1+(governmentCut (x.1.government,x.2)).2=
 x.1.completedUnitGross+x.1.additionalQualifiedRehabExpense := by
 simp [price143];grind

structure PriceTest where
 costAfterApplicableAdjustments : Nat
 averageAreaPrice : Nat
 targeted : Bool
 improvement : Bool
 deriving Repr,ToJson,FromJson
def meetsPrice (x : PriceTest) :=
 x.improvement ||
 10*x.costAfterApplicableAdjustments≤(if x.targeted then 11 else 9)*x.averageAreaPrice
theorem ninety_or_higher (x : PriceTest) (v : Bool) :
 some (meetsPrice x)=some v ↔ (v ↔ x.improvement ∨
 100*x.costAfterApplicableAdjustments≤90*x.averageAreaPrice ∨
 (x.targeted ∧ 100*x.costAfterApplicableAdjustments≤110*x.averageAreaPrice)) := by
 cases h:x.targeted <;>simp [meetsPrice,h,ExclusionLaw.sameAnswer v] <;>grind

-- Up to one third of the targeted financing, not one third of
-- the households. No §143(f)(3)(A) exemption upon assumption.
structure Pool where
 netProceeds : Nat
 firstOwnerOrExcepted : Nat
 targetedDollars : Nat
 targetedDollarsExceedingIncomeLimit : Nat
 allOrdinaryPassIncome : Bool
 allHomesPassLocationOccupancyAndCost : Bool
 allExistingDebtNewOrWithinReplacementExceptions : Bool
 allAssumptionsBoundByTestsIncludingIncome : Bool
 deriving Repr,ToJson,FromJson
def candidatePool (x : Pool) :=
 Issue.percentAtLeast 95 x.firstOwnerOrExcepted x.netProceeds &&
 3*x.targetedDollarsExceedingIncomeLimit≤x.targetedDollars && x.allOrdinaryPassIncome &&
 x.allHomesPassLocationOccupancyAndCost && x.allExistingDebtNewOrWithinReplacementExceptions &&
 x.allAssumptionsBoundByTestsIncludingIncome
theorem dollar_allowances (x : Pool) (v : Bool) :
 some (candidatePool x)=some v ↔ (v ↔ 0<x.netProceeds ∧ x.firstOwnerOrExcepted≤x.netProceeds ∧
 20*x.firstOwnerOrExcepted≥19*x.netProceeds ∧ x.targetedDollarsExceedingIncomeLimit≤x.targetedDollars/3 ∧
 x.allOrdinaryPassIncome ∧ x.allHomesPassLocationOccupancyAndCost ∧
 x.allExistingDebtNewOrWithinReplacementExceptions ∧ x.allAssumptionsBoundByTestsIncludingIncome) := by
 simp [candidatePool,Issue.percentAtLeast,ExclusionLaw.sameAnswer v];grind (splits:=13)
end TaxLaw.FinancingLaw
