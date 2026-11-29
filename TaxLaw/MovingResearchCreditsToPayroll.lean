import TaxLaw.OrdinaryAndSimplifiedCredits
namespace TaxLaw.ExpenseLaw
open Lean
open California (Date)

/-- IRC §41(h) election. Receipts and prior elections count
    all single-taxpayer members. For an individual include
    only trades or businesses. Group allocations include
    both statutory $250,000 amounts where applicable. -/
structure PayrollElection where
  taxYear : Nat
  aggregatedReceipts : Nat
  receiptsBeforeFiveYearPeriod : Bool
  exempt501 : Bool
  earlierElectionYears : Nat
  timelyUnrevokedAtCorrectLevel : Bool
  groupDollarAllocation : Nat
  partnershipOrS : Bool
  requested : Nat
  researchCredit : Nat
  otherwiseCarryForward39 : Nat
  deriving Repr, ToJson, FromJson

def availableForPayroll (x : PayrollElection) :=
 x.taxYear≥2016 && x.aggregatedReceipts<5000000 && !x.receiptsBeforeFiveYearPeriod &&
 !x.exempt501 && x.earlierElectionYears<5 && x.timelyUnrevokedAtCorrectLevel &&
 x.requested≤x.groupDollarAllocation && x.groupDollarAllocation≤(if x.taxYear≥2023 then 500000 else 250000)

def transfer41 (ca : Bool) (x : PayrollElection) :=
 if ca then some 0 else if !availableForPayroll x then none else
 let amount := min x.requested x.researchCredit
 some (if x.partnershipOrS then amount else min amount x.otherwiseCarryForward39)

def PayrollOption (x : PayrollElection) (v : Nat) :=
 x.taxYear≥2016 ∧ x.aggregatedReceipts<5000000 ∧ ¬x.receiptsBeforeFiveYearPeriod ∧
 ¬x.exempt501 ∧ x.earlierElectionYears<5 ∧ x.timelyUnrevokedAtCorrectLevel ∧
 x.requested≤x.groupDollarAllocation ∧ x.groupDollarAllocation≤500000 ∧
 (x.taxYear<2023 → x.groupDollarAllocation≤250000) ∧
 v≤x.requested ∧ v≤x.researchCredit ∧ (¬x.partnershipOrS → v≤x.otherwiseCarryForward39) ∧
 (v=x.requested ∨ v=x.researchCredit ∨ (¬x.partnershipOrS ∧ v=x.otherwiseCarryForward39))

theorem least_of_three (ca : Bool) (x : PayrollElection) (v : Nat) :
 transfer41 ca x=some v ↔ (ca ∧ v=0) ∨ (¬ca ∧ PayrollOption x v) := by
 cases ca <;> simp [transfer41,availableForPayroll,PayrollOption] <;> grind

structure TaxQuarter where
  returnFiled : Date
  inQuarter : Date
  remainingAtOpen : Nat
  employerSocialSecurity : Nat
  employerMedicare : Nat
  deriving Repr, ToJson, FromJson

def quarterCode (d : Date) := 4*d.year+d.quarter

def availableIn (x : TaxQuarter) :=
 x.returnFiled.valid && x.inQuarter.valid && x.inQuarter.year≥2023 &&
   quarterCode x.returnFiled<quarterCode x.inQuarter

structure PayrollDraw where
  againstSocialSecurity : Nat
  againstMedicare : Nat
  nextQuarter : Nat
  taxBeforeCreditForDeduction : Nat
  deriving DecidableEq, Repr, ToJson

def usePayroll (x : TaxQuarter) : Option PayrollDraw :=
 if !availableIn x then none else
 let ss := min 250000 (min x.employerSocialSecurity x.remainingAtOpen)
 let other := min (x.remainingAtOpen-ss) x.employerMedicare
 some ⟨ss,other,x.remainingAtOpen-ss-other,x.employerSocialSecurity+x.employerMedicare⟩

theorem off_dual_payroll_taxes (x : TaxQuarter) (v : PayrollDraw) :
  usePayroll x=some v ↔ availableIn x ∧
    Maximized 0 (min 250000 x.employerSocialSecurity) x.remainingAtOpen v.againstSocialSecurity ∧
    Maximized v.againstSocialSecurity x.employerMedicare x.remainingAtOpen v.againstMedicare ∧
    v.nextQuarter+v.againstSocialSecurity+v.againstMedicare=x.remainingAtOpen ∧
    v.taxBeforeCreditForDeduction=x.employerSocialSecurity+x.employerMedicare := by
  obtain ⟨a,b,c,d⟩ := v
  simp [usePayroll,Maximized];grind

def payrollOption (entity : Bool) : PayrollElection :=
 ⟨2025,4999999,false,false,4,true,500000,entity,500000,490000,385000⟩

def filedQuarter (year month : Nat) : TaxQuarter :=
 ⟨⟨year,month,1⟩,⟨2026,4,1⟩,385000,270000,80000⟩
end TaxLaw.ExpenseLaw
