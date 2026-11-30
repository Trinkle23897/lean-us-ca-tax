import TaxLaw.ForeignInvestmentProperty

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Overseas (Pools Moved)
structure DistributionCycle where
  investment : InvestmentYear
  currentAndOpening : Pools
  firstBefore1996ExcessPassive : Nat
  cash : Nat
  from1248 : Nat := 0
  successorOwnershipOrOriginalProved : Bool := true
  betweenCFCs : Bool := false
  hypotheticalDividend : Option DistributionAbroad := none
  -- No interleaved §962 groups or translation adjustments. Balances
  -- include current §951 and §951A, before the distribution.
  dollarsInOneGroupOrderingAndNoExtraAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson
structure OrderedCycle where
  firstPaid : Nat
  formerPassivePaid : Nat
  secondPaid : Nat
  remainingAfterCash : Pools
  tentativeProperty : Nat
  hypotheticalDeduction : Nat
  actual : Moved
  deriving Repr, DecidableEq, ToJson
def reductionForHypothetical (x : DistributionCycle) (otherwiseTaxable : Nat) : Option Nat := do
  let some p := x.hypotheticalDividend | return 0
  guard (valid245A p && p.cfc && p.domesticRecipient && !x.betweenCFCs &&
    p.screen.period.exDay == x.investment.lastCFCDate && p.screen.grossDividend == otherwiseTaxable &&
    nominal245A p ≤ otherwiseTaxable)
  return nominal245A p
def distributeBeforeInvestment (x : DistributionCycle) : Option OrderedCycle := do
  let i := x.investment
  let p := x.currentAndOpening
  guard (investmentValid i && x.successorOwnershipOrOriginalProved &&
    x.dollarsInOneGroupOrderingAndNoExtraAdjustmentsVerified && x.cash ≤ p.total &&
    x.from1248 ≤ p.second && x.firstBefore1996ExcessPassive ≤ p.first)
  let a := min x.cash p.first
  let legacy := DRD.ratio x.firstBefore1996ExcessPassive p.first a
  let b := min p.second (x.cash-a)
  let q := Overseas.leftAfter p x.cash
  let initialA := q.first-(x.firstBefore1996ExcessPassive-legacy)
  let eligible := International.weight (applicable956 i) i.ownershipShare
  guard (eligible ≤ q.second+q.normal && International.weight i.firstCategoryAfterDistributions i.ownershipShare == q.first)
  let before := if x.betweenCFCs then 0 else Overseas.deployed (shareholderQuarters i) initialA eligible
  let deduction ← reductionForHypothetical x (before-q.second)
  let property := before-deduction
  let moved := min q.second property
  let new := property-moved
  let closing : Pools := ⟨q.first+property,q.second-moved,q.normal-new⟩
  return ⟨a,legacy,b,q,before,deduction,⟨a+b,x.cash-a-b,property,moved,new,closing⟩⟩
def attributedIncomeRows (x : DistributionCycle) : List Finding :=
  let r := distributeBeforeInvestment x
  let own := r.isSome && !x.betweenCFCs
  let item := fun f => optionalAmount (r.map f)
  [item (·.actual.distributionExempt) ++ reviewIf r.isNone "Verify PTEP ownership, ordering and reconciled asset accounts.",
   amountIf own x.cash,item (·.actual.movedFromSecond),
   instructionIf own "Trace the U.S. recipient and successor interest through §958(a) chains.",
   amountIf (r.isSome && x.betweenCFCs) ((r.map (·.actual.distributionExempt)).getD 0),
   instructionIf r.isSome "Within classes apply current before accumulated earnings.",
   item (·.firstPaid),item (fun p => p.firstPaid-p.formerPassivePaid),item (·.formerPassivePaid),
   ratioIf r.isSome x.firstBefore1996ExcessPassive x.currentAndOpening.first,
   item (·.secondPaid),item (·.actual.taxableDividend),
   instructionIf (x.firstBefore1996ExcessPassive > 0) "Use historical §951(a)(1)(C).",
   item (·.actual.distributionExempt) ++ instructionIf own "Reduce E&P immediately without dividend treatment.",
   amountIf r.isSome x.from1248,
   item (·.actual.movedFromSecond) ++ item (·.actual.new951BAmount),
   item (·.remainingAfterCash.total)]
def fourAssetDates (asset : DomesticInvestment) : List AssetClosing :=
  [3,6,9,12].map (fun m => ⟨AccountingYear.monthEnd 2025 m,[asset]⟩)
def securedCFC (related : Bool) : InvestmentYear :=
  ⟨⟨1,1⟩,⟨2020,1,1⟩,⟨2025,12,31⟩,⟨2025,12,31⟩,365,365,0,100000,60000,0,0,3000,
    fourAssetDates (servicedDebt related),true⟩
def onSecuredDebt (related : Bool) : DistributionCycle :=
  {investment := securedCFC related,currentAndOpening := ⟨0,70000,30000⟩,
   firstBefore1996ExcessPassive := 0,cash := 60000,dollarsInOneGroupOrderingAndNoExtraAdjustmentsVerified := true}
def dividendInstead : DistributionCycle :=
  let d := internationalCompany
  let y : EarningsPool := ⟨⟨2025,1,1⟩,30000,0,[],false,false,false⟩
  let period : DividendWindow := {acquired := ⟨2024,1,1⟩,exDay := ⟨2025,12,31⟩,through := ⟨2025,12,31⟩}
  let share := {d with
    ownership245a := ⟨10000,10000⟩,attributed951b := ⟨10000,10000⟩,
    paidFrom := y,pools := [y],hybridAccountsAllocated := 0,screen := {d.screen with period, grossDividend := 30000}}
  {onSecuredDebt true with hypotheticalDividend := some share}
def distributionAnd956 (x : DistributionCycle) :=
  (distributeBeforeInvestment x).map (fun r => (r.tentativeProperty,r.hypotheticalDeduction,r.actual.movedFromSecond,r.actual.new951BAmount))
set_option maxRecDepth 50000 in
theorem dividend_before_deemed_amount :
    distributionAnd956 (onSecuredDebt true) = some (40000,0,10000,30000) ∧
    distributionAnd956 dividendInstead = some (40000,30000,10000,0) := by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
