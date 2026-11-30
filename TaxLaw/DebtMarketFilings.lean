import TaxLaw.StrippedCouponRights

namespace TaxLaw.BusinessCreditsLaw
open Lean
open Markets (Entry Four dual)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Secondary-sale amounts include current coupon and OID. When a
    coupon ledger is supplied the basis must already incorporate
    the same OID. Restrict secondary financing to taxable assets. -/
inductive DebtIncomeEvent where
  | couponHeld (holder : CouponYield)
  | secondary (transaction : SecondaryDebt) (currentOID : Option CouponYield)
  | ending (terms : DebtRetirement)
  deriving Repr, ToJson, FromJson

structure TaxAndBasis where
  income : Entry
  basis : Nat
  basisOnlyExempt : Nat := 0
  expenseAvailable : Nat := 0
  expenseDeferred : Nat := 0
  deriving Repr, DecidableEq, ToJson

def bookDebtItem : DebtIncomeEvent → Option TaxAndBasis
  | .couponHeld holder => do
    guard (!shortYield holder && !holder.life811b && !holder.savingsBond &&
      holder.debt.issuance.year ≤ 2025 && holder.debt.maturity.year ≥ 2025)
    let posted ← calculateAnnualOID holder
    return {income := {interest := posted.taxable},basis := posted.basisAfter,basisOnlyExempt := posted.taxExemptBasis}
  | .secondary x oid => do
    let timing ← priceSecondary x
    let income ← oid.mapM calculateAnnualOID
    let debt ← secondaryTerms x
    guard (!debt.shortSavingsOr453B && !x.borrowing.bank &&
      (!debt.taxExempt || x.borrowing.cost+x.borrowing.carryIn==0) &&
      (timing.timing.isSome || x.borrowing.carryIn==0) &&
      oid.all (fun h => exemptOID h == debt.taxExempt && h.debt.redemption==x.issue.redemption &&
        h.debt.issuance==x.issue.issuance && discountAtIssue h.debt == discountAtIssue x.issue) &&
      income.all (fun u => u.taxable ≤ x.taxableCouponAndOID && u.basisAfter == x.beforeCurrentMarketIncome))
    let expenses := timing.timing.getD ⟨x.borrowing.cost,0,0,0⟩
    return ⟨timing.income,timing.principalLeftInBasis,(income.map (·.taxExemptBasis)).getD 0,
      expenses.availableNow,expenses.remainder⟩
  | .ending r => do
    let endOfDebt ← settleRetirement r
    let short ← r.short.mapM billForYear
    let expense := short.bind (·.outlay)
    guard (r.short.all (fun b =>
      (b.reason == .investor || b.reason == .accrual) &&
      (match b.interest.status with | .sold => true | _ => false)))
    let gross := (r.short.map (·.interest.financing)).getD 0
    let timing := expense.getD ⟨gross,0,0,0⟩
    return ⟨endOfDebt.total,endOfDebt.adjusted,0,timing.availableNow,timing.remainder⟩

inductive DebtInvestor where
  | sale (old : Markets.DebtSale)
  | coupon (old : Coupon.Investor)
  | books (before : Personal.Input) (events : Four DebtIncomeEvent) (margin : Option Interest.Broker)
      (allInterestStateAndMinimumTaxAdjustmentsAndOtherEventsReconciled : Bool)
  deriving Repr, ToJson, FromJson

structure DebtInvestorResult where
  account : Four TaxAndBasis
  investmentInterest : Option (Interest.Sides Interest.Limitation)
  incomeTaxes : TaxedPositions
  deriving Repr, DecidableEq, ToJson

def attachDebtPortfolio (input : Personal.Input) (sets : Four TaxAndBasis) (financing : Option Interest.Broker) :
    Option DebtInvestorResult := do
  guard (Markets.supported input)
  let ledger := sets.map (·.income)
  let s := sets.federal
  let h := input.base.household
  let base := {input.base with household := {h with taxExemptInterest := h.taxExemptInterest+s.basisOnlyExempt}}
  let prepared := {input with base}
  match financing with
  | none =>
    guard (sets.all (·.expenseAvailable == 0))
    return ⟨sets,none,← passivePositions prepared ledger⟩
  | some loan =>
    guard (loan.current==s.expenseAvailable && s.income.ordinary==0 &&
      sets.all (fun p => p.income == s.income && p.expenseAvailable == loan.current && p.basisOnlyExempt == 0))
    let filing := {Markets.bookInput prepared ledger 0 with investmentLoan? := some loan}
    let r ← (Personal.calculate filing).toOption
    let m ← (Personal.prepare filing).toOption
    return ⟨sets,m.events.investmentLoan?,positionReturn ledger r⟩

def fileDebtMarkets : DebtInvestor → Option DebtInvestorResult
  | .sale old => do
    let s ← (Markets.sellDebt old).toOption
    let item := TaxAndBasis.mk s.allocation.income s.allocation.adjustedAtSale 0 0 0
    return ⟨dual item item,none,positionReturn (dual item.income item.income) s.owner⟩
  | .coupon old => do
    let q ← (Coupon.file old).toOption
    let side := fun (w : Coupon.Window) =>
      TaxAndBasis.mk {interest := Coupon.dollars w.allocation.taxableCents}
        (Coupon.dollars w.closingBasis) (Coupon.dollars w.allocation.exemptCents) 0 0
    let b := dual (side q.federalStrip) (side q.stateStrip)
    return ⟨b,none,positionReturn (b.map (·.income)) q.person⟩
  | .books input transactions margin ok => do
    guard ok
    attachDebtPortfolio input (← priceFour transactions bookDebtItem) margin

def investorInterestRule (k : String) (q : DebtInvestor) : Option (Resolution DebtInvestorResult) := do
  guard (["US:1271","US:1272","US:1273","US:1274","US:1274A","US:1275","US:1276","US:1277","US:1278",
    "US:1281","US:1282","US:1283","US:1286","US:1287","US:1288"].contains k)
  let v ← fileDebtMarkets q
  return .onlyWhen true v v

theorem investorInterest_exact (k : String) (q : DebtInvestor) (v : DebtInvestorResult) :
    resolve (investorInterestRule k) q = some v ↔ permits (investorInterestRule k) q v :=
  prescribed_effect _ _ _

def financedBondPortfolio : DebtInvestor :=
  let holding := DebtIncomeEvent.secondary {discountInMarket 99000 with borrowing := ⟨6000,0,false,false⟩} none
  let base := {Cases.baseline.base with household := {filing := .single,head := ⟨45,false⟩,wages := 180000}}
  let broker : Interest.Broker := ⟨6000,Interest.every 0,0,0,true⟩
  .books {base} (dual holding holding) (some broker) true

def taxableCorporateBill (accrued : Bool) : DebtInvestor :=
  let q := yearCrossingBill accrued
  let b := {q with bill := {q.bill with government := false},interest := ⟨0,0,0,0,false,.sold⟩}
  let ev := DebtIncomeEvent.ending {billRedemption accrued with short := some b}
  .books (Markets.pay 205000) (dual ev ev) none true

def appliesBearerRule : DebtInvestor :=
  let q := DebtIncomeEvent.ending
    {issued := ⟨2020,1,2⟩,bought := ⟨2020,1,2⟩,ended := ⟨2025,1,2⟩,proceeds := 106000,
     adjustedBeforeCurrent := 100000,registration := some (unregisteredNote false).facts,
     capitalClassificationNoMarketDiscountOrOtherRecaptureVerified := true}
  .books (Markets.pay 205000) (dual q q) none true

/-- Noninterest sold-property items are accounted for separately.
    One 18-month fixed redemption. First-year annual period under
    the regulations, normalized from the published semiannual rate. -/
def earnedSellerOID (cash : Bool) : DebtInvestor :=
  let note := {decemberInstallment false with
    sale := ⟨2025,1,1⟩,binding := none,termForAFRMonths := 18,payments := [⟨300000,3⟩],jointElection := cash}
  let d : PricedIssue :=
    {issuance := note.sale,maturity := ⟨2026,7,1⟩,terms := .seller note,redemption := 300000,
     publicOffer := false,pricingDatesAndExclusionsVerified := true}
  let price := ((discountAtIssue d).map (·.allocated)).getD 0
  let rate := ((pricingFacts note).map Markets.semiannualTestRate).getD 0
  let a := Markets.Accrual.mk price ((20000+rate)^2-20000^2) (20000^2) 0 365 365 0 0 0
  let y := DebtIncomeEvent.couponHeld
    {debt := d,periods := [⟨a,none⟩],bought := false,pricePaid := price,adjustedIssueWhenBought := price,
     redemptionRemainingWhenBought := d.redemption,basisBeforeNewOID := price,scheduleAndAdjustmentsVerified := true}
  .books (Markets.pay 205000) (dual y y) none true

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem seller_and_holder_use_one_issue_price :
    (fileDebtMarkets (earnedSellerOID false)).map (fun s =>
      (s.account.federal.basis,s.account.california.income.interest)) = some (294175,11312) ∧
    (fileDebtMarkets (earnedSellerOID true)).map (·.account.federal.income.interest) = some 0 :=
  by decide +kernel

theorem release_before_broker_limit :
    (fileDebtMarkets financedBondPortfolio).bind
      (fun s => s.investmentInterest.map (fun m => (m.us.allowed,m.us.next,m.ca.allowed))) =
        some (4501,1499,4501) ∧
    (fileDebtMarkets (taxableCorporateBill true)).map (·.account.federal.income.net) = some 1350 ∧
    (fileDebtMarkets appliesBearerRule).map (·.account.california.income.ordinary) = some 6000 :=
  by decide +kernel
end TaxLaw.BusinessCreditsLaw
