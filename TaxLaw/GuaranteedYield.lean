import TaxLaw.UltimateBorrowers
namespace TaxLaw.BondLaw
open Lean
structure Hedge where
 gross : Nat
 net : Nat
 spendable : Nat
 expectedOne : Nat
 expectedTwo : Nat
 expectedThree : Nat
 expectedFive : Nat
 guaranteedNonPurposeFourOrMoreYears : Nat
 nonspecifiedExemptBonds : Nat
 bonaFideDebtService : Nat
 pendingReinvestmentOrRedemption : Nat
 daysPending : Nat
 scheduleApprovedForConstructionOverFiveYears : Bool
 costs : Costs
 deriving Repr,FromJson,ToJson
-- Expectations exclude prospective changes of law and rates.
-- A construction ruling covers only the separately tested
-- portion on the reasonable schedule in the approved request.
def exceptedBalance (x : Hedge) :=
 x.nonspecifiedExemptBonds+x.bonaFideDebtService+
 (if x.daysPending>30 then 0 else x.pendingReinvestmentOrRedemption)
def hedge (x : Hedge) :=
 20*exceptedBalance x<19*x.net &&
 (20*x.expectedThree<17*x.spendable || 2*x.guaranteedNonPurposeFourOrMoreYears>x.gross)
def atEach (x : Hedge) :=
 10*x.expectedOne≥x.spendable && 10*x.expectedTwo≥3*x.spendable &&
 5*x.expectedThree≥3*x.spendable && 20*x.expectedFive≥17*x.spendable
def hedgeTest (x : Hedge) :=
 (hedge x,!hedge x || (counselPaid x.costs && (atEach x || x.scheduleApprovedForConstructionOverFiveYears)))
theorem hedge_then_expenditure (x : Hedge) (v : Bool × Bool) :
 some (hedgeTest x)=some v ↔
 (¬v.1 ↔ 100*exceptedBalance x≥95*x.net ∨
  (100*x.expectedThree≥85*x.spendable ∧ 100*x.guaranteedNonPurposeFourOrMoreYears≤50*x.gross)) ∧
 (v.2 ↔ (v.1 → counselPaid x.costs ∧ (x.scheduleApprovedForConstructionOverFiveYears ∨
 (100*x.expectedOne≥10*x.spendable ∧ 100*x.expectedTwo≥30*x.spendable ∧
  100*x.expectedThree≥60*x.spendable ∧ 100*x.expectedFive≥85*x.spendable)))) := by
 have h : ¬hedge x ↔ 100*exceptedBalance x≥95*x.net ∨
      (100*x.expectedThree≥85*x.spendable ∧ 100*x.guaranteedNonPurposeFourOrMoreYears≤50*x.gross) := by
   simp [hedge];omega
 have a : atEach x ↔ (100*x.expectedOne≥10*x.spendable ∧ 100*x.expectedTwo≥30*x.spendable ∧
   100*x.expectedThree≥60*x.spendable ∧ 100*x.expectedFive≥85*x.spendable) := by
   simp [atEach];omega
 rw [←h,←a]
 clear h a
 rcases v with ⟨u,w⟩
 simp [hedgeTest,ExclusionLaw.sameAnswer u,ExclusionLaw.sameAnswer w];grind
structure Renewal where
 originalCovered : Bool
 originalComplied : Bool
 otherwiseMeetsNow : Bool
 averageMaturityNoLater : Bool
 now : Nat
 outstanding : Nat
 originallySpendable : Nat
 expectedThree : Nat
 expectedFive : Nat
 spentBeforeAcrossAllOriginals : Nat
 spendableAcrossAllOriginals : Nat
 deriving Repr,FromJson,ToJson
def allowedRenewal (x : Renewal) :=
 if x.originalCovered then x.originalComplied && x.otherwiseMeetsNow else
 (x.averageMaturityNoLater && x.now≤x.outstanding) ||
 (20*x.expectedThree<17*x.originallySpendable && 20*x.expectedFive≥17*x.originallySpendable &&
   20*x.spentBeforeAcrossAllOriginals≥17*x.spendableAcrossAllOriginals)
theorem two_renewal_routes (x : Renewal) (v : Bool) :
 some (allowedRenewal x)=some v ↔
 if x.originalCovered then (v ↔ x.originalComplied ∧ x.otherwiseMeetsNow)
 else (v ↔ (x.now≤x.outstanding ∧ x.averageMaturityNoLater) ∨
  (100*x.expectedThree<85*x.originallySpendable ∧ 85*x.originallySpendable≤100*x.expectedFive ∧
  85*x.spendableAcrossAllOriginals≤100*x.spentBeforeAcrossAllOriginals)) := by
 simp [allowedRenewal,ExclusionLaw.sameAnswer v];grind
def holdFor (days : Nat) : Hedge :=
 ⟨10000,9000,9000,600,2000,4000,7300,1400,4500,3500,550,days,false,⟨false,100,98⟩⟩
end TaxLaw.BondLaw
