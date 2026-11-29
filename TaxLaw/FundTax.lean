import TaxLaw.FundDividends

namespace TaxLaw.Funds
open Lean SourceReading

structure Return where
  tests : Fund
  investmentIncomeBeforeDividendsAndFailureDeductionsUS : Nat
  ordinaryCompanyIncomeBeforeDividendsAndFailureDeductionsCA : Nat
  netGain : Nat
  ordinaryPaid2025 : Nat
  ordinarySpill : Option Spill
  gainsPaid : Nat
  noDisqualifyingEarnings : Bool
  minimumApplies : Bool
  caDistributionConditionMet : Bool
  noExemptInterestApportionmentOrOtherTaxesAndDeductionsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def cureCharges (ca : Bool) (q : Fund) :=
  incomeLevy ca q.income + assetTax ca q
def earned (ca : Bool) (x : Return) :=
  (if ca then x.ordinaryCompanyIncomeBeforeDividendsAndFailureDeductionsCA
   else x.investmentIncomeBeforeDividendsAndFailureDeductionsUS) - cureCharges ca x.tests
def paid (x : Return) := x.ordinaryPaid2025 + (x.ordinarySpill.map (previousYear false)).getD 0
def meets852a (x : Return) :=
  x.noDisqualifyingEarnings && 100*paid x ≥ 90*earned false x

def taxWithMinimum (s : Bool) (base : Nat) := max (if s then 800 else 0) (regular true base)

structure Bill where
  incomeBeforeDividends : Nat
  distributedOrdinary : Nat
  incomeAfterDividends : Nat
  separateGainBase : Nat
  regularTaxIncludingMinimum : Nat
  failureTax : Nat
  total : Nat
  deriving Repr, ToJson, DecidableEq

def entityTax (ca : Bool) (x : Return) : Bill :=
  let retained := x.netGain-x.gainsPaid
  let before := earned ca x + (if ca then x.netGain else 0)
  let base := before-paid x-(if ca then x.gainsPaid else 0)
  let charge := if ca then taxWithMinimum x.minimumApplies base
    else regular false base + regular false retained
  let failure := cureCharges ca x.tests
  ⟨before,paid x,base,if ca then 0 else retained,charge,failure,charge+failure⟩

def ricReady (x : Return) := valid x.tests && x.ordinarySpill.all validSpill &&
  x.noExemptInterestApportionmentOrOtherTaxesAndDeductionsConfirmed &&
  x.gainsPaid ≤ x.netGain &&
  cureCharges true x.tests ≤ x.ordinaryCompanyIncomeBeforeDividendsAndFailureDeductionsCA
def specialIncome : Article "CA:24871" :=
  ⟨direct (fun p => ricReady p && qualifies p.tests && p.caDistributionConditionMet &&
      p.noDisqualifyingEarnings) (entityTax true)⟩

structure Joint where
  qualification : Qualification
  federal : Option Bill
  california : Option Bill
  shareholderSpillYear : Option Nat
  both : Option Nat
  deriving Repr, ToJson, DecidableEq

def fundTax (x : Return) : Except String Joint := do
  if !ricReady x then throw "Establish four quarter closings, cure deductions, valid post-year payment, E&P, capital split and other exclusions in both jurisdictions."
  let q := evaluate x.tests
  let f := if q.qualifies851 && meets852a x then some (entityTax false x) else none
  let s := if q.qualifies851 && x.caDistributionConditionMet && x.noDisqualifyingEarnings
     then some (entityTax true x) else none
  return ⟨q,f,s,x.ordinarySpill.map (fun v => (attributes false v).2),
    do let u ← f; let b ← s; return u.total+b.total⟩

theorem regular_fund_minimum (p : Return) (h : p.minimumApplies) :
    800 ≤ (entityTax true p).regularTaxIncludingMinimum := by
  simp [entityTax,taxWithMinimum,h]; omega

def yearClose (days := 30) (added := 0) : Return :=
  ⟨portfolio days added,500000+added,500000+added,0,400000,some (later 15),0,true,true,true,true⟩

theorem cure_deduction :
    (entityTax false (yearClose 31)).regularTaxIncludingMinimum = 0 ∧
    (entityTax true (yearClose 31)).incomeAfterDividends = 32320 ∧
    (entityTax false (yearClose 30)).incomeAfterDividends = 50000 ∧
    (entityTax true (yearClose 31 5000)).incomeAfterDividends = 37320 :=
    by decide +kernel
end TaxLaw.Funds
