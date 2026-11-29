import TaxLaw.FinancedBasis
namespace TaxLaw.FinancingLaw
open Lean
open Incentives
structure AwardInfo where
 category : Plan
 inCreditYear : Nat
 authorizedAllocation : Nat
 qualifiedBasis : Nat
 allowedAndQualifiedHere : Bool
 deriving Repr,ToJson,FromJson
def localGenerated (future : Bool) (q : AwardInfo) : Option Nat :=
 if !(future || validOld q.category) then none else
 let n:=localRate future q.category q.inCreditYear
 some (if q.allowedAndQualifiedHere then min q.authorizedAllocation (DRD.ratio n 10000 q.qualifiedBasis) else 0)
def amountForYear (future : Bool) (q : AwardInfo) :=
 (localRate future q.category q.inCreditYear*q.qualifiedBasis+5000)/10000
theorem authorized_amount (future : Bool) (q : AwardInfo) (v : Nat) :
 localGenerated future q=some v ↔
 (future ∨ validOld q.category) ∧
 (¬q.allowedAndQualifiedHere → v=0) ∧
 (q.allowedAndQualifiedHere → v≤q.authorizedAllocation ∧ v≤amountForYear future q ∧
 (v=q.authorizedAllocation ∨ v=amountForYear future q)) := by
 simp [localGenerated,amountForYear,DRD.ratio];grind
def exampleFourth : AwardInfo := ⟨.newUnsubsidized 903 902 905,4,50000,1000000,true⟩
def firstAndResidual (f : Bool) (k : Plan) : Option (List Nat) :=
 if f || validOld k then some (rates f k) else none
def aggregateBps : Plan → Nat
 | .newUnsubsidized .. | .additionalSubsidized => 3000
 | .ordinarySubsidizedOrAtRisk .. => 1300
 | .olderSpecial => 9500
 | .farmworker => 7500
theorem aggregate_fixed (f : Bool) (k : Plan) (v : List Nat) :
 firstAndResidual f k=some v ↔ (validOld k ∨ f) ∧ v=rates f k ∧ v.length=4 ∧ v.sum=aggregateBps k := by
 cases f <;> cases k <;>simp [firstAndResidual,rates,aggregateBps,validOld] <;>grind
def lowIncomeAnnual (x : Housing) : Option Nat :=
 if complete x then some (firstSteps x) else none
theorem initial_year_shortfall (x : Housing) (v : Nat) :
 lowIncomeAnnual x=some v ↔ complete x ∧
 let ordinary:=annualFederal 2 x.occupants
 let initial:=annualFederal 1 x.occupants
 (¬x.fedEligibleGiven2025ServiceAndBondRules → v=0) ∧
 (x.fedEligibleGiven2025ServiceAndBondRules →
  (x.inCreditYear=1 → v=initial) ∧ (2≤x.inCreditYear → x.inCreditYear≤10 → v=ordinary) ∧
  (x.inCreditYear=11 → v+initial=ordinary) ∧ (x.inCreditYear=0 ∨ x.inCreditYear>11 → v=0)) := by
 simp [lowIncomeAnnual,firstSteps,annualFederal];grind
structure Ceilings where
 agencyCreditNeededEntireExtendedPeriod : Nat
 federalAllocationsPermitted : Nat
 furtherResourcesApartFromStateCredit : Nat
 deriving Repr,ToJson,FromJson
def needed (x : Ceilings) :=
 x.agencyCreditNeededEntireExtendedPeriod-(x.federalAllocationsPermitted+x.furtherResourcesApartFromStateCredit)
theorem residual_objective (x : Ceilings) (v : Nat) :
 some (needed x)=some v ↔ v+min x.agencyCreditNeededEntireExtendedPeriod
   (x.federalAllocationsPermitted+x.furtherResourcesApartFromStateCredit)=x.agencyCreditNeededEntireExtendedPeriod := by
 simp [needed];omega
end TaxLaw.FinancingLaw
