import TaxLaw.HeldTax

namespace TaxLaw.Financial
open Lean SourceReading

structure Charter where
  domesticBuildingLoan : Bool
  bankOrTrustOrganizedAndOperating : Bool
  domestic : Bool
  supervisedAndExamined : Bool
  substantialDepositsLoansOrFiduciary : Bool
  deriving Repr, ToJson, FromJson
def institution (q : Charter) :=
  q.domesticBuildingLoan || (q.domestic && q.bankOrTrustOrganizedAndOperating &&
    q.supervisedAndExamined && q.substantialDepositsLoansOrFiduciary)
def recognizedBank : Article "US:581" := ⟨direct (fun _ => true) institution⟩

inductive BankSecurity where
  | badDebtSecurity | stockOfBank (lowestDirectBPAnyClass : Nat)
  | debtOrREMICDisposition (otherEligibleInstitution : Bool)
def ordinaryBank (q : Charter) : BankSecurity → Bool
  | .badDebtSecurity => institution q
  | .stockOfBank amount => institution q && amount ≥ 8000
  | .debtOrREMICDisposition other => institution q || other
def securities : Article "US:582" :=
  ⟨direct (fun _ => true) (fun p : Charter × BankSecurity => ordinaryBank p.1 p.2)⟩

structure Loans where
  losses : Nat
  recoveries : Nat
  closing : Nat
  deriving Repr, ToJson, FromJson
structure History where
  charter : Charter
  current : Loans
  preceding : List Loans
  shorterPeriodApproved : Bool
  maximumAverageAssetBasisOfSelfOrControlledGroupSince1987 : Nat
  loansBase : Nat
  reserveBase : Nat
  beforeAddition : Nat
  requested : Nat
  deriving Repr, ToJson, FromJson

def large (p : History) := decide (500000000 < p.maximumAverageAssetBasisOfSelfOrControlledGroupSince1987)
def estimate (p : History) :=
  let all := p.current :: p.preceding
  let losses := (all.map Loans.losses).sum - (all.map Loans.recoveries).sum
  let experience := losses * p.current.closing / (all.map Loans.closing).sum
  let protectedBase := if p.current.closing < p.loansBase then
      p.reserveBase*p.current.closing/p.loansBase else p.reserveBase
  max experience protectedBase
def allowed (p : History) :=
  if large p then 0 else min p.requested (estimate p-p.beforeAddition)
def bankHistory (q : History) :=
  institution q.charter && q.current.closing > 0 &&
    (q.preceding.length == 5 || (q.preceding.length < 5 && q.shorterPeriodApproved))
def reasonableIncrease : Article "US:585" := ⟨direct bankHistory allowed⟩

theorem maximum_addition (q : History) :
    allowed q ≤ estimate q-q.beforeAddition ∧ (large q → allowed q = 0) := by
  unfold allowed; split <;> simp_all; omega

-- Deduction ceiling rounded down. Transition allocations rounded
-- cumulatively, preserving the last dollars even if not divisible by 9.
def newMethod (adjustment firstBP : Nat) : List Nat :=
  let a := min adjustment (DRD.ratio (max 1000 firstBP) 10000 adjustment)
  let rest := adjustment-a
  let b := (2*rest+4)/9
  let c := (5*rest+4)/9
  [a,b,c-b,rest-c]
theorem conversion_conserves (adjustment firstBP : Nat) :
    (newMethod adjustment firstBP).sum = adjustment := by
  simp only [newMethod,List.sum_cons,List.sum_nil]; omega

def paused (firstYear : Bool) (electBP outstandingSum equitySum : Nat) :=
  4*outstandingSum > 3*equitySum && !(firstYear && electBP > 1000)

structure Bank where
  loans : History
  preDeductionCompany : Corp.Corporation2025
  approvalToUseReserveCA : Bool
  directChargeOffApprovedBoth : Nat
  firstDisqualificationAdjustmentIfLarge : Nat
  firstBP : Nat
  sumQuarterNonperforming : Nat
  sumRegulatoryEquity : Nat
  parallelConversionApprovedNoOtherBasisOrBankRules : Bool
  deriving Repr, ToJson, FromJson
structure Paired where
  largeBank : Bool
  target : Nat
  reserveDeduction : Nat
  inclusionByFourCountedYears : List Nat
  paused2025 : Bool
  additionToTaxableUS : Int
  additionToTaxableCA : Int
  corporation : Corp.Both
  deriving Repr, ToJson

def bankTax (x : Bank) : Except String Paired := do
  let h := x.loans
  let c := x.preDeductionCompany
  if !bankHistory h || !x.parallelConversionApprovedNoOtherBasisOrBankRules ||
    x.firstBP > 10000 || x.firstBP < 1000 || x.sumRegulatoryEquity == 0 ||
    !c.state.bankOrFinancial || c.us.retained.isSome then
    throw "Domestic bank, net chargeoffs, base year, six year sums, history since 1987 and same recognized §481 adjustments required; no elective cut-off method."
  let converted := large h
  let schedule := if converted then newMethod x.firstDisqualificationAdjustmentIfLarge x.firstBP else []
  let wait := converted && paused true x.firstBP x.sumQuarterNonperforming x.sumRegulatoryEquity
  let adjust := if wait then 0 else schedule.headD 0
  let reserve := allowed h
  let directDeduction := x.directChargeOffApprovedBoth
  let u := (adjust:Int) - (if converted then directDeduction else reserve)
  let s := (adjust:Int) - (if converted || !x.approvalToUseReserveCA then directDeduction else reserve)
  let r ← Corp.calculate {c with operatingProfit := c.operatingProfit+u,
                                  stateAdjustmentBeforeSourcing := c.stateAdjustmentBeforeSourcing+s-u}
  return ⟨converted,estimate h,reserve,schedule,wait,u,s,r⟩

def loanBook (assets := 500000000) (nonperforming := 30000000) (election := 1000) : Bank :=
  let b : Charter := ⟨false,true,true,true,true⟩
  let year : Loans := ⟨60000,10000,390000000⟩
  let h : History := ⟨b,year,List.replicate 5 year,false,assets,200000000,30000,20000,80000⟩
  let q := Cases.company
  ⟨h,{q with operatingProfit := 2800000,state := {q.state with bankOrFinancial := true}},
     true,50000,70000,election,nonperforming,40000000,true⟩

theorem bank_thresholds :
    allowed (loanBook 500000000).loans = 30000 ∧
    allowed (loanBook 500000001).loans = 0 ∧
    !paused true 1000 30000000 40000000 ∧ paused true 1000 30000001 40000000 ∧
    !paused true 1001 30000001 40000000 ∧
    newMethod 70000 1000 = [7000,14000,21000,28000] := by decide +kernel
end TaxLaw.Financial
