import TaxLaw.DeductionOfCompanyDividends
import TaxLaw.SpecialCompanyDeductions
import TaxLaw.CompanyChecks
import TaxLaw.WaterEdgeInterestAllocation

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

-- Standalone calendar-year U.S. C company, one actual business dividend,
-- after §959 PTEP ordering. In the example the tested income and the
-- dividend come from different CFCs.
-- The company book is before that dividend, GILTI, the §§245/245A/250
-- deductions and the §24344(c) addback. Export receipts and deductible
-- interest are already in operating profit. The Form 100W apportionment
-- factors, ACE, CFC inclusions/exclusions, §25106 eliminations and any
-- other required adjustments are settled inputs, without NOLs, FTC,
-- §78, §1059, a capital loss carryback, BEAT, CAMT or other DRDs.
structure CrossBorderCompany where
  company : Corp.Corporation2025
  dividend : DistributionAbroad
  financedStock : Option Portfolio
  trade : ExportYear
  waterEdge : DRD.Edge
  foreignInvestmentInterestGeneral : Nat
  foreignInvestmentInterestProject : Nat
  capitalAndInterestAllocationsAndScopeEstablished : Bool
  deriving Repr, FromJson, ToJson

def foreignInterestAdjustment (y : CrossBorderCompany) :=
  offset2424 y.waterEdge y.foreignInvestmentInterestGeneral y.foreignInvestmentInterestProject
def netCaliforniaDividend (y : CrossBorderCompany) :=
  y.waterEdge.grossReceived - y.waterEdge.otherDeductionOr25106 -
    DRD.edge y.waterEdge + foreignInterestAdjustment y

theorem only_net_edge_deduction (y : CrossBorderCompany)
    (e : y.waterEdge.otherDeductionOr25106 ≤ y.waterEdge.grossReceived) :
    netCaliforniaDividend y + y.waterEdge.otherDeductionOr25106 +
      (DRD.edge y.waterEdge-foreignInterestAdjustment y) = y.waterEdge.grossReceived := by
  have h := DRD.no_double_elimination y.waterEdge e
  have c := (apply_cap_first y.waterEdge y.foreignInvestmentInterestGeneral y.foreignInvestmentInterestProject).1
  simp only [netCaliforniaDividend,foreignInterestAdjustment]
  omega

def crossBorderScope (y : CrossBorderCompany) :=
  let c := y.company
  let x := y.dividend
  let p := x.screen.period
  let e := y.waterEdge
  y.capitalAndInterestAllocationsAndScopeEstablished && valid245 x && valid245A x &&
  x.domesticRecipient && x.cfc && !x.pfic && !x.sale1248 && !x.deemed1291d2B &&
  x.fsc == .noFSC && !allECI x x.paidFrom && !separateTreaty x && p.exDay.year == 2025 &&
  (y.financedStock.all (fun k => portfolioOk k && !debtExcepted k &&
    k.exDay.stamp == p.exDay.stamp && k.acquisition.stamp == p.acquired.stamp)) &&
  e.waterEdgeReport && DRD.validEdge e && e.grossReceived == x.screen.grossDividend &&
  (y.foreignInvestmentInterestProject == 0 || (DRD.buildingProject e.work && e.remainingFromProject > 0)) &&
  eligibleYear y.trade && y.trade.begins.stamp == 20250101 && y.trade.domesticEligibleCorporation &&
  y.trade.grossup78On951A == 0 &&
  c.us.regularFTC == 0 && c.us.losses.isEmpty && c.us.retained.isNone &&
  !c.state.bankOrFinancial && c.state.ordinaryNOL == 0

def beforeAllowances (y : CrossBorderCompany) : Corp.Corporation2025 :=
  {y.company with
    federalAdjustment := y.company.federalAdjustment+y.dividend.screen.grossDividend+testedIncome y.trade
    stateAdjustmentBeforeSourcing := y.company.stateAdjustmentBeforeSourcing+netCaliforniaDividend y}

structure CrossBorderTax where
  californiaEdgeDeduction : Nat
  californiaInterestOffset : Nat
  californiaDividendNet : Nat
  usSource : Nat
  federal245 : Nat
  federal245A : Nat
  debtReduction246A : Nat
  federal250 : Nat
  federalTaxable : Nat
  stateTax : Int
  federalTax : Nat
  total : Int
  deriving Repr, ToJson, DecidableEq

def foreignIncomeTax (y : CrossBorderCompany) : Option CrossBorderTax := do
  guard (crossBorderScope y)
  let c := beforeAllowances y
  let base ← (Corp.calculate c).toOption
  let x := y.dividend
  let large := DRD.held x.ownership245a 2000
  let source := if otherwiseUS x then
    DRD.ratio (us245EP x) (totalPools (post1986 x)) (domesticPart x) else 0
  let abroad := nominal245A x
  let nominal := nominal245 x
  let reduction := (y.financedStock.map (fun p => debtReduction p nominal)).getD 0
  let drd := nominal-reduction
  let pay := base.federal.beforeLoss-abroad
  guard (source+abroad ≤ x.screen.grossDividend && pay ≥ drd)
  let exportAt := fun (div : Nat) => nominal250 {y.trade with taxableWithout250 := pay-div}
  let initial := exportAt drd
  let w : DRD.Worksheet := ⟨pay,if large then source else 0,
    if large then drd else 0,if large then 0 else drd,initial,false⟩
  let available := DRD.limit w
  let allowed := available.large+available.small
  -- Confirm the worksheet and Form 8993 agree on the same underlying
  -- taxable income even if the dividends-received deduction was limited.
  guard (exportAt allowed == initial)
  let change := allowed+abroad+available.section250
  let r ← (Corp.calculate {c with federalAdjustment := c.federalAdjustment-change}).toOption
  guard (r.federal.beat == 0 && !r.federal.camtApplicable && r.federal.beforeLoss ≥ 0)
  return ⟨DRD.edge y.waterEdge,foreignInterestAdjustment y,netCaliforniaDividend y,source,allowed,
          abroad,reduction,available.section250,r.federal.loss.taxable,r.california.tax,r.federal.netTax,r.netTax⟩

def exportTaxRule (k : String) (q : CrossBorderCompany) : Option (Resolution CrossBorderTax) :=
  if ["US:245","US:245A","US:246","US:246A","US:250","24411","24344"].contains k then
    (foreignIncomeTax q).map fun y => .onlyWhen true y y else none
theorem exportTax_cases (k : String) (q : CrossBorderCompany) (v : CrossBorderTax) :
    resolve (exportTaxRule k) q = some v ↔ permits (exportTaxRule k) q v :=
  prescribed_effect _ _ _

def worldCompany (votes : Nat) : CrossBorderCompany :=
  let s := {Cases.company.state with
    apportionment := .singleSales, activities := {Cases.regularCA with sales := ⟨140000,280000⟩}}
  let p : EarningsPool := ⟨⟨2025,1,1⟩,100000,10000,[],false,false,false⟩
  let stake : DRD.Stake := ⟨votes,6000⟩
  let x := {internationalCompany with
    ownership245a := stake, attributed951b := stake, pools := [p], paidFrom := p,
    firstQualifyingYear := ⟨2024,1,1⟩,
    hybridAccountsAllocated := 0, screen := {internationalCompany.screen with grossDividend := 10000}}
  let fees : ExportReceipt := {kind := .financialServices,grossNetOfGoods := 20000}
  let e := {sampleExport 17 with receipts := fees :: (sampleExport 17).receipts,grossup78On951A := 0}
  let edge : DRD.Edge := ⟨true,1000,1000,1000,votes,10000,0,0,⟨false,0,0,false,false⟩⟩
  ⟨{Cases.company with state := s},x,none,e,edge,0,0,true⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem half_vote_on_two_returns :
    foreignIncomeTax (worldCompany 5000) =
      some ⟨0,0,10000,1000,650,9000,0,42500,92988,4862,19527,24389⟩ ∧
    foreignIncomeTax (worldCompany 5001) =
      some ⟨7500,0,2500,1000,650,9000,0,42500,93319,4531,19597,24128⟩ :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
