import TaxLaw.RiskOfConversion
namespace TaxLaw.FinancingLaw
open Lean
structure Cash where
 complianceYear : Nat
 availableAfterReserves : Nat
 paidEquityExcludingUnpaidInvestorNotes : Nat
 firstYearClosingAdjustedBasis : Nat
 electedEquityCash : Nat
 electedOtherCashUsingFloorSpaceOperatingCosts : Nat
 accumulatedFromUnavailableFirstFiveDistributions : Nat
 deriving Repr,ToJson,FromJson
-- Maximum whole-dollar disbursement without exceeding the
-- equity limit; the caller may instead supply cents throughout.
def equityCash (x : Cash) :=
 min (2*x.paidEquityExcludingUnpaidInvestorNotes/25) (2*x.firstYearClosingAdjustedBasis/125)
def distribution (x : Cash) :=
 x.electedEquityCash+x.electedOtherCashUsingFloorSpaceOperatingCosts+
   (if x.complianceYear≤15 then x.accumulatedFromUnavailableFirstFiveDistributions else 0)
def retainOrRestrict (x : Cash) : Option (Nat × Nat) :=
 if x.complianceYear=0 || x.complianceYear>30 || x.electedEquityCash>equityCash x then none
 else some (min x.availableAfterReserves (distribution x),x.availableAfterReserves-distribution x)
theorem aggregate_not_per_owner (x : Cash) (v : Nat × Nat) :
 retainOrRestrict x=some v ↔
 1≤x.complianceYear ∧ x.complianceYear≤30 ∧
 100*x.electedEquityCash≤8*x.paidEquityExcludingUnpaidInvestorNotes ∧
 500*x.electedEquityCash≤8*x.firstYearClosingAdjustedBasis ∧
 v.1+v.2=x.availableAfterReserves ∧ v.1≤distribution x ∧ (v.2≠0 → v.1=distribution x) := by
 cases v;simp [retainOrRestrict,equityCash];grind
def ownerCash (year : Nat) : Cash := ⟨year,30000,300000,1000000,16000,5000,4000⟩

structure Increase where
 yearInComplianceFirstIncrease : Nat
 creditClaimComplianceYear : Nat
 firstYearClosingQualifiedBasis : Nat
 newClosingQualifiedBasis : Nat
 unexhaustedAward : AwardInfo
 deriving Repr,ToJson,FromJson
def increaseInfo (x : Increase) :=
 {x.unexhaustedAward with
   inCreditYear:=x.creditClaimComplianceYear+1-x.yearInComplianceFirstIncrease,
   qualifiedBasis:=x.newClosingQualifiedBasis-x.firstYearClosingQualifiedBasis}
def addedYears (f : Bool) (x : Increase) : Option Nat :=
 if x.yearInComplianceFirstIncrease≤1 || x.yearInComplianceFirstIncrease>30 ||
    x.creditClaimComplianceYear<x.yearInComplianceFirstIncrease ||
    x.creditClaimComplianceYear≥x.yearInComplianceFirstIncrease+4 ||
    x.newClosingQualifiedBasis≤x.firstYearClosingQualifiedBasis then some 0
 else localGenerated f (increaseInfo x)
theorem increase_has_own_clock (f : Bool) (x : Increase) (v : Nat) :
 addedYears f x=some v ↔
 if x.yearInComplianceFirstIncrease≥2 ∧ x.yearInComplianceFirstIncrease≤30 ∧
    x.yearInComplianceFirstIncrease≤x.creditClaimComplianceYear ∧
    x.creditClaimComplianceYear≤x.yearInComplianceFirstIncrease+3 ∧
    x.newClosingQualifiedBasis>x.firstYearClosingQualifiedBasis
 then localGenerated f (increaseInfo x)=some v else v=0 := by
 simp [addedYears];grind

structure HighCostBoost where
 difficultyOrCensusTract : Bool
 designatedUnder42d5Bv : Bool
 federalBasedOnExactly100Percent : Bool
 halfRestrictedToSpecialNeeds : Bool
 extraAllocation1B : Bool
 subsidizedFarmworkerSpecialRate : Bool
 year : Nat
 eligibleBasis : Nat
 credit : Nat
 agencyDeterminesEquivalentReductionForExchange : Bool
 deriving Repr,ToJson,FromJson
def atThirty (x : HighCostBoost) : Bool := 10*x.credit≤3*x.eligibleBasis
def particularBoost (f : Bool) (x : HighCostBoost) :=
 if f then x.designatedUnder42d5Bv && x.halfRestrictedToSpecialNeeds
 else (x.difficultyOrCensusTract && x.halfRestrictedToSpecialNeeds) || x.extraAllocation1B
-- Three alternative routes in the order ordinary, special, exchange.
def enhanced (f : Bool) (x : HighCostBoost) :=
 (x.difficultyOrCensusTract && x.federalBasedOnExactly100Percent,
  (particularBoost f x && atThirty x) ||
    (2018≤x.year && (x.subsidizedFarmworkerSpecialRate || (f && x.extraAllocation1B))),
  x.agencyDeterminesEquivalentReductionForExchange && atThirty x)
theorem high_cost_routes (f : Bool) (x : HighCostBoost) (v : Bool × Bool × Bool) :
 some (enhanced f x)=some v ↔
 (v.1 ↔ x.difficultyOrCensusTract ∧ x.federalBasedOnExactly100Percent) ∧
 (v.2.1 ↔ (particularBoost f x ∧ 100*x.credit≤30*x.eligibleBasis) ∨
   (x.year≥2018 ∧ (x.subsidizedFarmworkerSpecialRate ∨ (f ∧ x.extraAllocation1B)))) ∧
 (v.2.2 ↔ x.agencyDeterminesEquivalentReductionForExchange ∧ 100*x.credit≤30*x.eligibleBasis) := by
 rcases v with ⟨a,b,c⟩
 simp [enhanced,atThirty,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c];grind
end TaxLaw.FinancingLaw
