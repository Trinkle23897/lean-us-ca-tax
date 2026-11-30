import TaxLaw.CivilAwardTaxLimits
import TaxLaw.FundTax
namespace TaxLaw.EntityIncomeLaw
open Lean
def qualification851 (p : Funds.Fund) :=
   if Funds.valid p then some (Funds.qualifies p) else none

theorem portfolios_and_income (p : Funds.Fund) (b : Bool) :
    qualification851 p=some b ↔ Funds.valid p ∧
     (b ↔ p.domesticallyRegisteredEligibleAndElection ∧ p.year.length=4 ∧
       (90*(p.income.other+p.income.qualified) ≤ 100*p.income.qualified ∨ p.income.scheduleReasonableCause) ∧
        ∀ q ∈ p.year, Funds.assess q ≠ .failed) := by
    have ratio := (Funds.income_cure_difference p.income).2
    simp [qualification851,Funds.qualifies]; grind

def failureTax (ca : Bool) (x : Funds.Portfolio) :=
    if Funds.checkQuarter x then some (Funds.assetLevy ca (Funds.assess x) x.cure.netIncomeDuringFailure)
    else none

def assetFailureWithRelief (x : Funds.Portfolio) :=
  let s := x.cure
  !Funds.diversified x.closing && !(s.alreadyPassedPriorQuarter && !s.acquisitionDiscrepancy) &&
   !(s.acquisitionDiscrepancy && s.daysAfterCloseToFix.any (·≤30)) &&
   s.timelyCureAfterIdentification && !Funds.smallFailure s.failingAssets (Funds.assets x.closing) &&
      s.scheduleAndReasonableCause

theorem substantial_failure (p : Funds.Portfolio) :
    Funds.assess p = .reliefTax ↔ assetFailureWithRelief p := by
    simp [Funds.assess, Funds.resolution,assetFailureWithRelief]; grind

theorem fund_relief_levy (ca : Bool) (x : Funds.Portfolio) (n : Nat) :
    failureTax ca x=some n ↔ Funds.checkQuarter x ∧
     let threshold := if ca then 12500 else 50000
     let tax := Funds.regular ca x.cure.netIncomeDuringFailure
     (¬assetFailureWithRelief x ∧ n=0) ∨
     (assetFailureWithRelief x ∧ threshold≤n ∧ tax≤n ∧ (n=threshold ∨ n=tax)) := by
    have used := substantial_failure x
    simp [failureTax,Funds.assetLevy]; grind

def investmentTaxable (ca : Bool) (p : Funds.Return) :=
    Funds.ricReady p && Funds.qualifies p.tests &&
      (if ca then p.caDistributionConditionMet && p.noDisqualifyingEarnings else Funds.meets852a p)

def ricBill (ca : Bool) (x : Funds.Return) :=
    if investmentTaxable ca x then some (Funds.entityTax ca x) else none

theorem retained_gains_in_tax_base (ca : Bool) (p : Funds.Return) (v : Funds.Bill) :
    ricBill ca p=some v ↔ investmentTaxable ca p ∧
     v.incomeBeforeDividends=Funds.earned ca p+(if ca then p.netGain else 0) ∧
     v.distributedOrdinary=Funds.paid p ∧
     v.incomeAfterDividends=v.incomeBeforeDividends-
                  (v.distributedOrdinary+(if ca then p.gainsPaid else 0)) ∧
     v.separateGainBase=(if ca then 0 else p.netGain-p.gainsPaid) ∧
     v.regularTaxIncludingMinimum=(if ca then Funds.taxWithMinimum p.minimumApplies v.incomeAfterDividends
           else Funds.regular false v.incomeAfterDividends + Funds.regular false v.separateGainBase) ∧
     v.failureTax=Funds.cureCharges ca p.tests ∧ v.total=v.regularTaxIncludingMinimum+v.failureTax := by
    cases ca <;> cases v <;> simp [ricBill,Funds.entityTax,Nat.sub_sub] <;> grind

theorem income_test_charge (ca : Bool) (x : Funds.IncomeTest) (n : Nat) :
    some (Funds.incomeLevy ca x)=some n ↔
    let paid := ¬ca ∧ x.scheduleReasonableCause ∧ ¬Funds.income90 x
    (¬paid ∧ n=0) ∨ (paid ∧ n=(9*x.other-x.qualified+4)/9) := by
    simp [Funds.incomeLevy,Funds.income90]; grind

def changedPortfolio (days : Nat) : Funds.Portfolio :=
    let q := (Funds.portfolio days).year
    q[1]'(by simp [q,Funds.portfolio])
def gainsRetained (paid := 10000) :=
    {(Funds.yearClose 30) with gainsPaid:=paid,netGain:=20000}
end TaxLaw.EntityIncomeLaw
