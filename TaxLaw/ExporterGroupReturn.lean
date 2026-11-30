import TaxLaw.ExportCommissionLimits
import TaxLaw.DomesticExporterShares
import TaxLaw.CompanyChecks
import TaxLaw.PartialForeignItems
import TaxLaw.CompanyAndInvestorAmounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
/-- 2025 single C parent, only California taxpayer in the group. Parent profit
    is before commission and DISC inclusions. The sales factor eliminates
    intercompany receipts and includes the external export once. The
    commission is the only DISC receipt. All accumulated earnings arose
    after 1984 while both corporations filed in one CA combined group.
    The shareholder pays and deducts the §995(f) charge in a later year. -/
structure ParentAndDISC where
  parent : Corp.Corporation2025
  group : Multistate.EdgeGroup
  commission : CommissionAnalysis
  election : Overseas.DiscElection
  parAllYear : Nat
  decemberAssets : List DiscAsset
  opening : Overseas.Pools
  stockBasis : Nat
  cash : Nat
  singleUSOwnerAndContinuingEligibleSubsidiary : Bool
  combinedFactorAndPriorDividendsEliminable : Bool
  verifiedAssetsAndNoOtherInclusionsOrSpecialDeductions : Bool
  deriving Repr, ToJson, FromJson
def commissionExporter (x : ParentAndDISC) : DomesticExporter :=
  {ledger := ⟨[x.commission.sale],x.decemberAssets,x.verifiedAssetsAndNoOtherInclusionsOrSpecialDeductions⟩,
   incorporatedUnderStateLaw := true,ineligible := .none,singleClassAtAllTimes := true,
   minimumParEveryDay := x.parAllYear,election := x.election,priorWithTaxedOrDeferredIncome := x.opening.total > 0,
   returnFiledAndMandatedByRegulation := false,profitOnDisqualifiedReceipts := 0,
   priorMonthEnds := [],cure := none,formedForDISC := true,directParentOwnedThroughout := ⟨1,1⟩,
   acquiredByParentThenTransferred := none,
   calendarContinuingAndIneligibleStatusAfterFilmRuleVerified := x.singleUSOwnerAndContinuingEligibleSubsidiary}
def parentShare (x : ParentAndDISC) (n : Nat) : OwnershipOfDISC :=
  {current := true,corporation := true,foreignHolder := false,subject511 := false,
   opening := x.opening,currentPositive := n,deficit := 0,
   income := {taxable := n,exportReceipts := exportBase x.commission.sale},before1985 := 0,
   priorDividendOnThisStockUncredited := 0,cost := x.stockBasis,priorFailure := none,
   cureForAssets := 0,cureForReceipts := 0,ordinaryPayout := x.cash,actualDuring2032Interval := false,
   realizedDispositionGain := 0,recognizedDispositionGain := 0,attributableAccumulatedWhileHeld := 0,
   endsEntityOtherThanRelocation := false,redemption := false,redemptionEPCharged := 0,
   taxWithoutCarrybacks := 0,taxIfDeferredIncluded := 0,
   soleShareClass365DayUntilSaleWithEstablishedSourcesAndTax := x.singleUSOwnerAndContinuingEligibleSubsidiary}
structure ExportGroupLiability where
  commission : Nat
  includedInStateGroup : Nat
  shareholder : ChangesOfDISC
  tax : CompanyTaxes
  federalIfDeferredTaxed : Nat
  deriving Repr, ToJson, DecidableEq
def parentAndExporterTaxes (x : ParentAndDISC) : Option ExportGroupLiability := do
  let c := x.parent
  let sale := x.commission.sale
  let n ← allowedDiscProfit x.commission
  let fee := n+x.commission.separateDISCCost
  let cls ← statusOfExporter (commissionExporter x)
  guard (cls.entityExemptSubtitleA && sale.baseOfCommission.isSome && sale.receiptsOrOtherGrossIncome == fee &&
     x.group.electionYear ≤ 2025 && x.combinedFactorAndPriorDividendsEliminable && x.opening.normal == 0 &&
     exportBase sale ≤ 10000000 && c.state.activities.sales.total ≥ exportBase sale &&
     (c.state.apportionment matches .singleSales) && !c.state.bankOrFinancial &&
     c.us.losses.isEmpty && c.us.retained.isNone && c.us.regularFTC == 0)
  let s := {Multistate.abroad 10000 false with
    territory := .state,groupFacts := x.group,discOrExportTrade := true,worldwideItem := n,booksUSItem := n}
  let (inc,den) ← CompanyGroupLaw.edgeAmount ⟨s,none⟩
  guard (den == 1)
  let v ← exportAccounts (parentShare x n)
  -- §246(d) denies the dividends-received deduction on these amounts.
  let owner := dividendsFromDISC v+v.gainBeyondBasis
  let base := {c with
    operatingProfit := c.operatingProfit-fee,
    federalAdjustment := c.federalAdjustment+owner,
    stateAdjustmentBeforeSourcing := c.stateAdjustmentBeforeSourcing+inc}
  let now ← (Corp.calculate base).toOption
  guard (!now.federal.camtApplicable && now.federal.beat == 0 && v.gainBeyondBasis == 0)
  let trial := Corp.federal (now.federal.beforeLoss+v.deferred) c.us
  let interest := Overseas.deferralInterestCents trial.netTax now.federal.netTax
  return ⟨fee,inc.toNat,{v with ownerInterestCents := interest},companyTaxLines now,trial.netTax⟩
def combinedExportRule (k : String) (x : ParentAndDISC) : Option (Resolution ExportGroupLiability) :=
  if ["US:11","US:246","US:991","US:992","US:993","US:994","US:995","US:996","23151","25106","25110"].contains k then
    (parentAndExporterTaxes x).map (fun r => .onlyWhen true r r) else none
theorem combinedExport_cases (k : String) (x : ParentAndDISC) (v : ExportGroupLiability) :
    resolve (combinedExportRule k) x = some v ↔ permits (combinedExportRule k) x v :=
  prescribed_effect _ _ _
def westCoastExport (cash : Nat) : ParentAndDISC :=
  let activities := {Cases.regularCA with sales := ⟨280000,480000⟩}
  let c := {Cases.company with state := {activities,apportionment := .singleSales}}
  let r : DiscReceipt :=
    {kind := .goods,receiptsOrOtherGrossIncome := 40000,baseOfCommission := some 200000,
     product := some (manufacturedProduct 10)}
  let a := 61000-cash
  let fees : CommissionAnalysis := ⟨r,true,68000,6000,0,0,none,20000,.sharedProfit,true⟩
  ⟨c,⟨2025,true,true,true,true⟩,fees,⟨true,45,false,0,false,false,none⟩,10000,
   [{kind := .domesticDeposit,basis := a,fairValue := a}],⟨0,17000,0⟩,10000,cash,true,true,true⟩
def westCoastExportBill (cash : Nat) :=
  (parentAndExporterTaxes (westCoastExport cash)).map (fun r =>
   ((r.commission,r.includedInStateGroup,r.shareholder.primary),
    (r.shareholder.deferred,r.shareholder.ownerInterestCents),(r.tax.federalTax,r.tax.californiaTax)))
set_option maxRecDepth 90000 in
theorem exporter_state_eliminates_both_distributions :
    westCoastExportBill 4000 = some ((40000,34000,2000),(17000,14866),(12422,4847)) ∧
    westCoastExportBill 51000 = some ((40000,34000,2000),(0,0),(22292,4847)) ∧
    westCoastExportBill 51001 = none :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
