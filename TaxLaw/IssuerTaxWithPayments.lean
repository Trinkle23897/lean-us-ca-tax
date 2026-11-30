import TaxLaw.CaliforniaIssuerAccount

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure IssuerCashYear where
  firm : JointTaxableIssuer
  federal : DepositHistory
  california : DepositHistory
  stateRelief : StateEstimateRelief := {}
  stateFinancialPrior : Option BankEstimate := none
  quick : Option QuickApplication := none
  -- Select only when all and only CA receipts credited in 2025
  -- were paid and deductible in 2025. Otherwise use the firm's
  -- independently verified deduction, including eligible accruals.
  exactlyStateCreditsIn2025Deductible : Bool
  fullCalendarFromFirstWithNoOtherTaxesOrExtensions : Bool
  deriving FromJson, ToJson, Repr
def firmAfterDeposits (x : IssuerCashYear) :=
  let f := x.firm
  if x.exactlyStateCreditsIn2025Deductible then
    let taxableYearPayments := paymentsBy EnterpriseLaw.calendar25.ends x.california.payments
    {f with company := {f.company with stateDeduction := .paidOrAccrued ((taxableYearPayments+50)/100)}}
  else f
def issuerFederalBase (v : Corp.FederalTax) : Advance.TaxBase :=
  ⟨v.regular,0,0,v.addedCAMT,v.beat,0,v.foreignCredit⟩
def fedYearFromFirm (x : IssuerCashYear) (r : EnterpriseLaw.CompanyResult) : FederalDepositYear :=
  let u := r.tax.federal
  ⟨.corporate (issuerFederalBase u) u.addedCAMT false,x.federal,x.quick,x.fullCalendarFromFirstWithNoOtherTaxesOrExtensions⟩
def stateYearFromFirm (x : IssuerCashYear) (r : EnterpriseLaw.CompanyResult) : StateDepositYear :=
  let c := r.tax.california
  ⟨⟨true,c.tax.toNat,c.minimum.toNat,1,[]⟩,x.california,.ordinary,x.firm.company.state.bankOrFinancial,
    x.stateFinancialPrior,x.stateRelief,x.fullCalendarFromFirstWithNoOtherTaxesOrExtensions⟩

structure ReturnBalance where
  taxCents : Nat
  creditsAfterAdjustmentCents : Nat
  balanceBeforeEstimatedPenalty : Int
  underpaymentAndQuickPenaltiesCents : Nat
  balanceWithEstimatedPenalty : Int
  deriving Repr, ToJson, DecidableEq
def finalAccount (tax : Nat) (paid : PaymentAccount) (quick : Option AdjustmentResult) : ReturnBalance :=
  let returned := (quick.map (fun r => 100*(r.credited+r.refunded))).getD 0
  let credits := paid.totalCreditsCents-returned
  let extra := paid.estimatedPenaltyCents + (quick.map (·.surchargeCents)).getD 0
  let left := (100*(tax:Int)) - credits
  ⟨100*tax,credits,left,extra,left+extra⟩
theorem return_reconciles (tax : Nat) (a : PaymentAccount) (r : Option AdjustmentResult) :
    let b := finalAccount tax a r
    b.balanceWithEstimatedPenalty + b.creditsAfterAdjustmentCents =
      (b.taxCents:Int) + b.underpaymentAndQuickPenaltiesCents := by
  simp only [finalAccount]; omega
structure PaidIssuer where
  year : PeriodTaxes
  us : FederalEstimatedPayments
  ca : StateEstimatedPayments
  federalBalance : ReturnBalance
  stateBalance : ReturnBalance
  deriving Repr, ToJson, DecidableEq
def companyDeposits (x : IssuerCashYear) : Option PaidIssuer := do
  guard x.fullCalendarFromFirstWithNoOtherTaxesOrExtensions
  let r ← (EnterpriseLaw.corporation (firmAfterDeposits x)).toOption
  let us ← federalDepositAccount (fedYearFromFirm x r)
  let ca ← stateDepositAccount (stateYearFromFirm x r)
  return ⟨splitChapters r,us,ca,finalAccount r.tax.federal.netTax us.payments us.adjustment,
    finalAccount r.tax.california.tax.toNat ca.payments none⟩
def combinedDepositsRule (key : String) (x : IssuerCashYear) : Option (Resolution PaidIssuer) :=
  if ["US:11","US:6425","US:6655","19021","19023","19025","19142","19144","19145","19147","19148",
      "19149","23151","23151.1","23153","23181","23183","23186","23501","23503"].contains key then
    (companyDeposits x).map fun a => .onlyWhen true a a else none
theorem combinedDeposits_cases (k : String) (q : IssuerCashYear) (a : PaidIssuer) :
    resolve (combinedDepositsRule k) q = some a ↔ permits (combinedDepositsRule k) q a :=
  prescribed_effect _ _ _

def periodOfEarnings (month : Nat) : IssuerCashYear :=
  let firm := EnterpriseLaw.stable ⟨.operating,false⟩
  let fed := [⟨1,⟨2025,12,15⟩,1914400⟩]
  let ca := [⟨1,⟨2025,4,15⟩,80000⟩,⟨2,⟨2025,12,15⟩,804000⟩]
  ⟨firm,⟨noPastEstimate,true,fed,annualOnly false month⟩,
    ⟨noPastEstimate,true,ca,annualOnly true month⟩,{},none,none,false,true⟩
def taxesAndPenalties (x : IssuerCashYear) :=
  (companyDeposits x).map (fun p => (p.year.taxes.totalTax,p.us.payments.estimatedPenaltyCents,p.ca.payments.estimatedPenaltyCents))
set_option maxRecDepth 100000 in
theorem timing_changes_penalty_in_both_states :
    taxesAndPenalties (periodOfEarnings 3) = some (27984,47545,21607) ∧
    taxesAndPenalties (periodOfEarnings 7) = some (27984,0,0) := by decide +kernel

def paidAcrossYears (in2025 : Bool) : IssuerCashYear :=
  let a := periodOfEarnings 7
  let last : Date := if in2025 then ⟨2025,12,31⟩ else ⟨2026,1,2⟩
  let ca := [⟨1,⟨2025,4,15⟩,400000⟩,⟨2,last,484000⟩]
  {a with
    exactlyStateCreditsIn2025Deductible := true
    california := ⟨businessHistory 4000 50000,true,ca,{}⟩
    federal := ⟨businessHistory 11000 50000,true,[⟨1,⟨2025,4,15⟩,1914400⟩],{}⟩}
def cashYearBalance (x : IssuerCashYear) :=
  (companyDeposits x).map fun y =>
    (y.year.taxes.stateDeductionOnFederal,y.federalBalance.balanceWithEstimatedPenalty,
     y.stateBalance.balanceWithEstimatedPenalty)
set_option maxRecDepth 100000 in
theorem dates_control_the_cash_deduction :
    cashYearBalance (paidAcrossYears true) = some (8840,0,0) ∧
    cashYearBalance (paidAcrossYears false) = some (4000,101600,0) := by decide +kernel
def quickCompany (apply : Bool) : IssuerCashYear :=
  let x := paidAcrossYears true
  let a := { (release4466 false).form with
    projected := regularAnnualBase 19000
    released := some ⟨⟨2026,3,16⟩,2000,0⟩ }
  {x with quick := if apply then some a else none
          federal := {x.federal with payments := [⟨1,⟨2025,4,15⟩,2100000⟩]}}
set_option maxRecDepth 100000 in
theorem quick_keeps_original_payments :
    (companyDeposits (quickCompany true)).map (·.us.payments) =
      (companyDeposits (quickCompany false)).map (·.us.payments) ∧
    (companyDeposits (quickCompany true)).map (·.federalBalance.balanceWithEstimatedPenalty) = some 14477 := by
  decide +kernel
end TaxLaw.CorporateEarningsLaw
