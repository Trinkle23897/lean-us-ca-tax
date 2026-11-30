import TaxLaw.HybridDeductionsReading
import TaxLaw.InterestReturn
import TaxLaw.CompanyAndInvestorAmounts
import TaxLaw.IssuerTaxWithPayments

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure HybridTaxYear where
  year : HybridYear
  -- Profit before the listed royalties and all interest.
  before : Interest.TaxableCompany
  stateHistory : Option DepositHistory := none
  -- Agreement on characterization and on denial under both laws.
  -- For a deposit comparison, only SB 711 §100 changes liability.
  -- All installments otherwise payable under the ordinary schedule.
  samePaymentsAndAmountsWithoutOtherTimingOrAllocationIssues : Bool
  deriving Repr, FromJson, ToJson
def taxesAfterHybrid (x : Interest.TaxableCompany) (interestDenied royaltiesAllowed : Nat) :=
  Interest.corpReturn
    {firm := Interest.deductCompany x.firm royaltiesAllowed royaltiesAllowed,
     expense := {x.expense with interest := x.expense.interest-interestDenied}}

theorem permanently_denied_vs_deferred (b : Interest.Business) (denial : Nat)
    (h : denial ≤ b.current) :
    let e := Interest.business {b with entity := .c,current := b.current-denial}
    denial + e.federalAllowed + e.federalForNextYear = b.current+b.priorUS ∧
    denial + e.californiaCurrent = b.current := by
  simp only [Interest.business,Interest.carryAt]
  split <;> simp_all <;> omega

structure EnactmentPayment where
  without24428 : Nat
  beforeReliefPenaltyCents : Nat
  with19142 : StateEstimatedPayments
  balance : ReturnBalance
  deriving Repr, DecidableEq, ToJson
def currentBasedDeposits (x : Corp.Both) (h : DepositHistory) : StateDepositYear :=
  ⟨⟨true,x.california.tax.toNat,x.california.minimum.toNat,1,[]⟩,h,.ordinary,false,none,{},true⟩

-- When all the old-law installments were timely paid, the
-- new shortfalls are wholly attributable to this change. The
-- installment ledger limits relief to each actual shortfall.
def addedBy24428 (h : DepositHistory) (old current : Corp.Both) : Option EnactmentPayment := do
  guard (h.methods.annual.isNone && h.methods.seasonal.isNone)
  let prev ← stateDepositAccount (currentBasedDeposits old h)
  guard (prev.payments.installments.all (fun p => p.shortfallCents == 0))
  let year := currentBasedDeposits current h
  let normal ← stateDepositAccount year
  let after ← stateDepositAccount {year with
    relief := {increasedUnderpaymentFromLawChapteredAndOperative2025 := normal.basedOnCurrentCents}}
  return ⟨prev.annualTax,normal.payments.estimatedPenaltyCents,after,finalAccount after.annualTax after.payments none⟩

structure HybridAccounts where
  deniedInterest : Nat
  deniedRoyalties : Nat
  deductibleRoyalties : Nat
  adjustedTaxableIncome : Int
  interest : Interest.BusinessAmounts
  taxes : CompanyTaxes
  deposits : Option EnactmentPayment
  deriving Repr, DecidableEq, ToJson
def annualHybridAccounts (x : HybridTaxYear) : Option HybridAccounts := do
  let s := x.year
  let b := x.before
  guard (validHybridYear s && s.payer == .domestic && s.stateTreatmentReconciled &&
    s.period.begins.stamp == 20250101 && s.period.ends.stamp == 20251231 &&
    x.samePaymentsAndAmountsWithoutOtherTimingOrAllocationIssues && Payout.commonC b.firm &&
    b.firm.state.activities.daysInYear == 365 && !b.firm.state.bankOrFinancial && b.expense.floorIncluded == 0 &&
    s.payments.all (fun p => p.currencyGain988 == 0 && (p.kind == .interest || p.kind == .royalty)))
  let interest := ((s.payments.filter borrowing267A).map (·.amount)).sum
  let royalties := ((s.payments.filter (fun p => p.kind == .royalty)).map (·.amount)).sum
  let denied := roundDollars (annualHybridDenial s true)
  let disallowed := roundDollars (annualHybridDenial s false)
  guard (denied ≤ interest && interest ≤ b.expense.interest && disallowed ≤ royalties)
  let t ← (taxesAfterHybrid b denied (royalties-disallowed)).toOption
  let account ← match x.stateHistory with
    | none => pure none
    | some hist => do
      let old ← (taxesAfterHybrid b 0 royalties).toOption
      let cash ← addedBy24428 hist old.tax t.tax
      pure (some cash)
  return ⟨denied,disallowed,royalties-disallowed,t.atiForLimit,t.expense,companyTaxLines t.tax,account⟩
def hybridChargesRule (key : String) (x : HybridTaxYear) : Option (Resolution HybridAccounts) :=
  if ["US:267A","24428","24344"].contains key || (key == "19142" && x.stateHistory.isSome) then
    (annualHybridAccounts x).map (fun v => .onlyWhen true v v) else none
theorem hybridCharges_cases (k : String) (q : HybridTaxYear) (r : HybridAccounts) :
    resolve (hybridChargesRule k) q = some r ↔ permits (hybridChargesRule k) q r :=
  prescribed_effect _ _ _

def domesticRoyaltyOrInterest (another : Nat) : HybridTaxYear :=
  let cash : DepositHistory := ⟨businessHistory 10000 120000,true,[⟨1,⟨2025,4,15⟩,486200⟩],{}⟩
  ⟨groupRebate another,Interest.cSample 1,some cash,true⟩
def costsOfMismatchedLoan (n : Nat) := (annualHybridAccounts (domesticRoyaltyOrInterest n)).bind fun p =>
  p.deposits.map fun s =>
    ((p.deniedInterest,p.interest.californiaCurrent,p.interest.federalAllowed,p.interest.federalForNextYear),
     (p.taxes.californiaTax,p.taxes.federalTax,s.beforeReliefPenaltyCents != 0),
     (s.balance.underpaymentAndQuickPenaltiesCents,s.balance.balanceWithEstimatedPenalty))
set_option maxRecDepth 140000 in
set_option maxHeartbeats 11000000 in
theorem enactment_affects_balances_and_carry :
    costsOfMismatchedLoan 1999 = some ((0,75000,46541,28459),(4862,16505,false),(0,0)) ∧
    costsOfMismatchedLoan 2000 = some ((48000,27000,27000,0),(9105,19718,true),(0,424300)) := by
  constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
