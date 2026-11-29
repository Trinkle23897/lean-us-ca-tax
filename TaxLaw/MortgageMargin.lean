import TaxLaw.MCCPurchaseCases
namespace TaxLaw.FinancingLaw
open Lean
structure Fees where
 directlyAttributableExcludingCategoriesBelow : Nat
 sellerPoints : Nat
 otherPersonReceiptsNotPoints : Nat
 usualAcquisitionOutsideProgram : Nat
 expectedProfitRebate : Nat
 comparableFeesAndOrdinaryCharges : List (Nat × Nat)
 originationAndOtherPoints : Nat
 deriving Repr,ToJson,FromJson
def ancillary (x : Fees) := (x.comparableFeesAndOrdinaryCharges.map (fun p=>p.1-p.2)).sum
def effectivePayments (x : Fees) :=
 x.directlyAttributableExcludingCategoriesBelow+x.sellerPoints+
 (x.otherPersonReceiptsNotPoints-x.usualAcquisitionOutsideProgram)+ancillary x+x.originationAndOtherPoints
theorem no_rebate_or_ordinary_cost (x : Fees) (v : Nat) :
 some (effectivePayments x)=some v ↔ v+min x.otherPersonReceiptsNotPoints x.usualAcquisitionOutsideProgram =
 x.directlyAttributableExcludingCategoriesBelow+x.sellerPoints+x.otherPersonReceiptsNotPoints+
 ancillary x+x.originationAndOtherPoints := by simp [effectivePayments];omega

structure Surplus where
 otherNonpurposeEarningsIncludingSignedDispositions : Int
 earningsAtIssueYield : Int
 incomeOnExcess : Nat
 unusedMarginFixedAtYieldDetermination : Nat
 deriving Repr,ToJson,FromJson
def returnable (x : Surplus) :=
 (x.otherNonpurposeEarningsIncludingSignedDispositions-x.earningsAtIssueYield).toNat+
 x.incomeOnExcess-x.unusedMarginFixedAtYieldDetermination
theorem profit_after_unused_spread (x : Surplus) (v : Nat) :
 some (returnable x)=some v ↔ (v:Int) =
 max 0 (max 0 (x.otherNonpurposeEarningsIncludingSignedDispositions-x.earningsAtIssueYield)+
 x.incomeOnExcess-x.unusedMarginFixedAtYieldDetermination) := by simp [returnable];omega
structure Spread where
 effectiveAndIssueYieldPPM : Int × Int
 prescribedActuarialFHAIssuePriceAndMaturity : Bool
 veteranIssue : Bool
 surplus : Surplus
 promptlyReturnedToMortgagors : Nat
 priorElectionToPayUS : Bool
 timelyFiveYearIntervalsAndOtherInstallmentsVerified : Bool
 usPaidNow : Nat
 previouslyPaidToUS : Nat
 finalDaysAfterLastRedemption? : Option Nat
 deriving Repr,ToJson,FromJson
def rebateChoice (x : Spread) :=
 let outstanding:=returnable x.surplus-x.previouslyPaidToUS
 if x.priorElectionToPayUS then x.timelyFiveYearIntervalsAndOtherInstallmentsVerified &&
   (match x.finalDaysAfterLastRedemption? with
    | some n => n≤60 && x.usPaidNow≥outstanding
    | none => decide (10*x.usPaidNow≥9*outstanding))
 else decide (x.promptlyReturnedToMortgagors≥returnable x.surplus)
def spreadOK (x : Spread) : Option Bool :=
 if !x.prescribedActuarialFHAIssuePriceAndMaturity then none else
 some (x.effectiveAndIssueYieldPPM.1-x.effectiveAndIssueYieldPPM.2≤11250 &&
      (!x.veteranIssue || rebateChoice x))
theorem added_to_148 (x : Spread) (v : Bool) :
 spreadOK x=some v ↔ x.prescribedActuarialFHAIssuePriceAndMaturity ∧
 (v ↔ x.effectiveAndIssueYieldPPM.1≤x.effectiveAndIssueYieldPPM.2+11250 ∧
 (x.veteranIssue →
  (¬x.priorElectionToPayUS ∧ x.promptlyReturnedToMortgagors≥returnable x.surplus) ∨
  (x.priorElectionToPayUS ∧ x.timelyFiveYearIntervalsAndOtherInstallmentsVerified ∧
   (if x.finalDaysAfterLastRedemption?.isSome then
     x.finalDaysAfterLastRedemption?.getD 61≤60 ∧ x.usPaidNow+x.previouslyPaidToUS≥returnable x.surplus
    else 10*x.usPaidNow+9*x.previouslyPaidToUS≥9*returnable x.surplus)))) := by
 cases h:x.finalDaysAfterLastRedemption? <;> cases e:x.priorElectionToPayUS <;>
    simp [spreadOK,rebateChoice,e,h,ExclusionLaw.sameAnswer v] <;> grind
def exampleSpread (loan : Int) (paid : Nat) : Spread :=
 ⟨(loan,40000),true,true,⟨11000,10000,50,50⟩,0,true,true,paid,100,none⟩
end TaxLaw.FinancingLaw
