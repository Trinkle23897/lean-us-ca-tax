import TaxLaw.HistoricalMortgage
namespace TaxLaw.FinancingLaw
open Lean
structure Cooperative where
 corporation216b1EntitlesShareholderByStock : Bool
 shareOfCooperativeDebt : Nat
 nonTargetedAndRegApprovalToCombineForAvailability : Bool
 electedAtIssue : Bool
 bindsEveryShareToAdjustedPriceImprovementAndEquityCap : Bool
 bindsNetSurplusToPermittedUsesAndNoDirectBenefitToHolders : Bool
 beforeOrAtCutoffInFormer143a1B : Option Bool
 qualifiesThroughoutRentalProjectPeriod : Bool
 deriving Repr,ToJson,FromJson
def limitedEquity (x : Cooperative) :=
 x.corporation216b1EntitlesShareholderByStock && x.electedAtIssue &&
 x.bindsEveryShareToAdjustedPriceImprovementAndEquityCap &&
 x.bindsNetSurplusToPermittedUsesAndNoDirectBenefitToHolders
def hasRentalRules (x : Cooperative) :=
 if limitedEquity x then x.beforeOrAtCutoffInFormer143a1B else some false
structure StockEffects where
 attributedUnitAndDebt : Nat
 combineForH : Bool
 irrevocableElectionAndNo216DuringProjectIncludingSuccessor : Bool
 applyResidentialBondRules : Bool
 treatAsRentalHousing : Bool
 deriving Repr,DecidableEq,ToJson
def ownerShares (x : Cooperative) : Option StockEffects :=
 if !x.corporation216b1EntitlesShareholderByStock then none
 else (hasRentalRules x).map fun r=>⟨x.shareOfCooperativeDebt,x.nonTargetedAndRegApprovalToCombineForAvailability,
 x.electedAtIssue,r,r&&x.qualifiesThroughoutRentalProjectPeriod⟩
theorem distinct_effects_of_election (x : Cooperative) (v : StockEffects) :
 ownerShares x=some v ↔ x.corporation216b1EntitlesShareholderByStock ∧
 v.attributedUnitAndDebt=x.shareOfCooperativeDebt ∧
 v.combineForH=x.nonTargetedAndRegApprovalToCombineForAvailability ∧
 v.irrevocableElectionAndNo216DuringProjectIncludingSuccessor=x.electedAtIssue ∧
 (if limitedEquity x then x.beforeOrAtCutoffInFormer143a1B=some v.applyResidentialBondRules
    else v.applyResidentialBondRules=false) ∧
 (v.treatAsRentalHousing ↔ v.applyResidentialBondRules ∧ x.qualifiesThroughoutRentalProjectPeriod) := by
 cases v;cases h:x.beforeOrAtCutoffInFormer143a1B <;>
 cases l:limitedEquity x <;>simp [ownerShares,hasRentalRules,l,h] <;>grind

-- No geographic inference from the printed locality string.
structure Market where
 withinMetropolitan? : Option String
 uncoveredCountyPortionOrEquivalent : Option String
 recentCountyInformationInsufficient : Bool
 sufficientSubstituteChosenBySecretary : Option String
 deriving Repr,ToJson,FromJson
def statisticalArea (x : Market) : Option String :=
 if let some m:=x.withinMetropolitan? then some m else
 if x.uncoveredCountyPortionOrEquivalent.isSome && x.recentCountyInformationInsufficient &&
     x.sufficientSubstituteChosenBySecretary.isSome
 then x.sufficientSubstituteChosenBySecretary else x.uncoveredCountyPortionOrEquivalent
theorem substitute_for_county (x : Market) (v : String) :
 statisticalArea x=some v ↔ x.withinMetropolitan?=some v ∨
 (x.withinMetropolitan?=none ∧
  ((x.uncoveredCountyPortionOrEquivalent=some v ∧
    (x.sufficientSubstituteChosenBySecretary=none ∨ ¬x.recentCountyInformationInsufficient)) ∨
   (x.uncoveredCountyPortionOrEquivalent≠none ∧ x.recentCountyInformationInsufficient ∧
    x.sufficientSubstituteChosenBySecretary=some v))) := by
 cases a:x.withinMetropolitan? <;> cases b:x.uncoveredCountyPortionOrEquivalent <;>
   cases c:x.sufficientSubstituteChosenBySecretary <;>simp [statisticalArea,a,b,c] <;>grind
-- The two Secretaries consider all four criteria. A positive
-- finding on every criterion is not required.
def areaReview (x : Bool × Bool × Bool × Bool) :=
 x.1 && x.2.1 && x.2.2.1 && x.2.2.2
theorem stock_need_potential_plan (x : Bool × Bool × Bool × Bool) (v : Bool) :
 some (areaReview x)=some v ↔ (v ↔ x.1 ∧ x.2.1 ∧ x.2.2.1 ∧ x.2.2.2) := by
 simp [areaReview,and_assoc,ExclusionLaw.sameAnswer v]
end TaxLaw.FinancingLaw
