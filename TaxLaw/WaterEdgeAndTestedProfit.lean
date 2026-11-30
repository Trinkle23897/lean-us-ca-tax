import TaxLaw.ForeignBaseFindings
import TaxLaw.PartialForeignItems
import TaxLaw.TestedIncomeByPeriod
import TaxLaw.CompanyChecks
import TaxLaw.CreditAging

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
/-- One wholly owned CFC, two categories of foreign-source business.
    Scope excludes deferrals, royalty income, special apportionment,
    actual distributions and other adjustments in either return. -/
structure SingleCFCBusiness where
  parent : Corp.Corporation2025
  foreignSalesProfit : CFCIncomeTranche
  unrelatedBusiness : CFCIncomeTranche
  foreignSalesLevy : Nat
  foreignGeneralLevy : Nat
  quarters : TangibleQuarters
  interestNet : Nat
  californiaTaxableBusiness : Nat
  foreignSalesFactor : Nat
  additionalCaliforniaElection : Bool
  group : Multistate.EdgeGroup
  expenseChargedAgainstF : Nat
  expenseChargedAgainstTested : Nat
  generalHistory : International.HistoryFTC
  sameEPAndNoOtherInclusionsOrExclusions : Bool
  electionsExpenseSourcingAndUnitaryGroupVerified : Bool
  deriving Repr, ToJson, FromJson
def internationalTranches (x : SingleCFCBusiness) (forCA : Bool) :=
  let sale := x.foreignSalesProfit
  let elected := sale.highTaxElected || (forCA && x.additionalCaliforniaElection)
  [evaluatedTranche {sale with highTaxElected := elected},evaluatedTranche x.unrelatedBusiness]
def combinedCFCValid (x : SingleCFCBusiness) :=
  let c := x.parent
  let sale := x.foreignSalesProfit
  let other := x.unrelatedBusiness
  let income := internationalTranches x false
  x.sameEPAndNoOtherInclusionsOrExclusions && x.electionsExpenseSourcingAndUnitaryGroupVerified &&
  (c.state.apportionment matches .singleSales) && !c.state.bankOrFinancial && c.us.losses.isEmpty &&
  c.us.regularFTC == 0 && c.us.retained.isNone && c.state.ordinaryNOL == 0 &&
  trancheValid sale && trancheValid other && !other.highTaxElected && !sale.usSourceECINonTreaty &&
  !other.usSourceECINonTreaty && (sale.transaction matches .sale _) && regularFBC (evaluatedTranche sale) &&
  (other.transaction matches .generalBusiness) && (bases954 income).test == .usual &&
  sale.effectiveDenominator > 0 && x.foreignSalesLevy ≤ sale.expensesIncludingInterest &&
  x.foreignGeneralLevy ≤ other.expensesIncludingInterest && x.quarters.fullClosings.length == 4 &&
  x.foreignSalesFactor > 0 && International.validFor x.generalHistory .general
def profitForOwner (x : SingleCFCBusiness) := ((internationalTranches x false).map netOfItem).sum
def edgeStream (x : SingleCFCBusiness) (n : Nat) : Option Nat := do
  let member := Multistate.controlledAbroad (earnedFBC (internationalTranches x true))
  let line := {member with
    groupFacts := x.group,worldwideItem := n,currentEP := profitForOwner x,
    usSales := ⟨0,x.foreignSalesFactor⟩}
  let (num,den) ← CompanyGroupLaw.edgeAmount ⟨line,none⟩
  return DRD.ratio 1 den num.toNat
def testedForeignActivities (x : SingleCFCBusiness) : TestedAllocation :=
  let a := x.foreignSalesProfit
  let o := x.unrelatedBusiness
  let t := if exemptHighTax (evaluatedTranche a) then TestedIncomeSource.highTaxException else .subpartItem
  ⟨[⟨t,a.grossAfterNetting,a.expensesIncludingInterest-x.foreignSalesLevy,x.foreignSalesLevy,x.foreignSalesLevy⟩,
    ⟨.included,o.grossAfterNetting,o.expensesIncludingInterest-x.foreignGeneralLevy,x.foreignGeneralLevy,x.foreignGeneralLevy⟩],
    x.quarters,x.interestNet,0,[],true,true⟩
structure CorporationWithOneCFC where
  federalF : Nat
  section78onF : Nat
  tested : Overseas.GrossUp
  deduction250 : Nat
  stateF : Nat
  combinedItem : Nat
  combinedOutsideSales : Nat
  generalCredit : International.CreditYear
  testedCredit : International.CreditYear
  taxes : CompanyTaxes
  deriving Repr, DecidableEq, ToJson
def singleForeignCompanyTax (x : SingleCFCBusiness) : Option CorporationWithOneCFC := do
  guard (combinedCFCValid x)
  let included ← edgeStream x x.californiaTaxableBusiness
  let sales ← edgeStream x x.foreignSalesFactor
  let activities := x.parent.state.activities
  let parent := {x.parent with
    stateAdjustmentBeforeSourcing := x.parent.stateAdjustmentBeforeSourcing+included,
    state := {x.parent.state with activities := {activities with
      sales := ⟨activities.sales.here,activities.sales.total+sales⟩}}}
  let f := earnedFBC (internationalTranches x false)
  let taxF := if f == 0 then 0 else x.foreignSalesLevy
  let gilti ← netInclusion951A (testedForeignActivities x)
  let a := f+taxF
  let g := gilti.inclusion+gilti.gross
  let gross := {parent with federalAdjustment := parent.federalAdjustment+a+g}
  let trial ← (Corp.calculate gross).toOption
  let before := trial.federal.beforeLoss
  let d := DRD.initial250 ⟨0,0,0,gilti.inclusion,gilti.gross,before⟩
  guard (before ≥ d.giltiDeduction)
  let deduction := (DRD.limit ⟨before,0,0,0,d.giltiDeduction,false⟩).section250
  let base := {gross with federalAdjustment := gross.federalAdjustment-deduction}
  let pre ← (Corp.calculate base).toOption
  let federal := pre.federal
  let global := federal.loss.taxable
  guard (x.expenseChargedAgainstF ≤ a && x.expenseChargedAgainstTested+deduction ≤ g &&
    !federal.camtApplicable && federal.beat == 0)
  let general := a-x.expenseChargedAgainstF
  let tested := g-deduction-x.expenseChargedAgainstTested
  guard (general+tested ≤ global)
  let gc := International.agedFTC ⟨.general,taxF,general,global,federal.regular,x.generalHistory⟩
  let tc := International.agedFTC ⟨.section951A,gilti.creditBeforeLimit,tested,global,federal.regular,
                                    ⟨List.replicate 10 0,0⟩⟩
  let us := {base.us with regularFTC := gc.usedCurrent+gc.usedCarried+tc.usedCurrent}
  let both ← (Corp.calculate {base with us}).toOption
  return ⟨f,taxF,gilti,deduction,earnedFBC (internationalTranches x true),included,sales,gc,tc,companyTaxLines both⟩
def combinedForeignProfitRule (k : String) (x : SingleCFCBusiness) : Option (Resolution CorporationWithOneCFC) :=
  if ["US:11","US:78","US:250","US:904","US:951","US:951A","US:952","US:954","US:960",
      "23051.5","23151","25110"].contains k then
    (singleForeignCompanyTax x).map (fun r => .onlyWhen true r r) else none
theorem combinedForeignProfit_cases (k : String) (x : SingleCFCBusiness) (v : CorporationWithOneCFC) :
    resolve (combinedForeignProfitRule k) x = some v ↔ permits (combinedForeignProfitRule k) x v :=
  prescribed_effect _ _ _
def stateOnlyHighTax (us california : Bool) : SingleCFCBusiness :=
  let parent := {Cases.company with state := {Cases.company.state with apportionment := .singleSales}}
  let a : CFCIncomeTranche :=
    {transaction := .sale {},relation := {directReverseOrIndirect := Overseas.percentOwned 60},
     grossAfterNetting := 25000,expensesIncludingInterest := 5000,
     effectiveLevy := 5000,effectiveDenominator := 25000,highTaxElected := us}
  let b : CFCIncomeTranche :=
    {transaction := .generalBusiness,grossAfterNetting := 88000,expensesIncludingInterest := 8000}
  -- One state, general-category sales. Assume the $643 of state
  -- franchise tax above the domestic-only liability is allocable to
  -- those sales under the established §1.861-8(e)(6) method.
  let foreignExpense := if us || california then 0 else 643
  ⟨parent,a,b,5000,8000,⟨List.replicate 4 300000,0,0⟩,0,113000,200000,california,⟨2025,true,true,true,true⟩,
    foreignExpense,0,⟨List.replicate 10 0,0⟩,true,true⟩
def positionAbroad (us ca : Bool) :=
  (singleForeignCompanyTax (stateOnlyHighTax us ca)).map (fun r =>
    ((r.federalF,r.tested.inclusion,r.deduction250),(r.stateF,r.combinedItem,r.combinedOutsideSales),
     (r.generalCredit.usedCurrent,r.testedCredit.usedCurrent),(r.taxes.californiaTax,r.taxes.federalTax)))
set_option maxRecDepth 120000 in
theorem state_only_election_moves_both_taxes :
    positionAbroad false false = some ((20000,50000,27500),(20000,22600,40000),(5000,4000),(9483,21034)) ∧
    positionAbroad false true = some ((20000,50000,27500),(0,0,0),(5000,4000),(8840,21169)) ∧
    positionAbroad true false = some ((0,50000,27500),(0,0,0),(0,4000),(8840,20919)) :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
