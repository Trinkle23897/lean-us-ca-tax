import TaxLaw.IndependentLoan
import TaxLaw.IndependentSenior

namespace TaxLaw.IndependentFederalAlternatives
open Lean StatutoryCheck CheckWorksheetEducation

/- The §221(e)(1) offset uses the earnings excluded by reason of §529(c)(9).
   The second column tests the narrower "interest paid" wording in IRS guidance.
   Both amounts are deductions, not a choice granted to the filer. -/
structure LoanFacts where
  borrower : Borrower
  -- One entry per debt. Earnings applied to principal, never the entire repayment.
  principalEarningsByDebt : List (Option Nat)
  deriving Repr, ToJson, FromJson

structure LoanFigures where
  allRepaymentEarningsDollars : Nat
  interestOnlyEarningsDollars : Nat
  deriving Repr, DecidableEq, ToJson

def interestPart (d : Debt) (principal : Option Nat) : Option Debt := do
  let t := d.excluded529RepaymentEarnings
  let a := d.paidInterestIncludingPaymentsOnBehalf
  let p ← principal <|> (if a == 0 || t == 0 then some t else none)
  if p ≤ t && t - p ≤ a then some {d with excluded529RepaymentEarnings := t - p}
  else none

theorem split_exact (d : Debt) (p : Nat) :
    (interestPart d (some p)).isSome = true ↔
      p ≤ d.excluded529RepaymentEarnings ∧
      d.excluded529RepaymentEarnings - p ≤ d.paidInterestIncludingPaymentsOnBehalf := by
  simp [interestPart]

def checkSplit := "Match each loan with the part of excluded earnings applied to principal."

def bothLoans (judge : Borrower → Outcome Nat) (x : LoanFacts) : Outcome LoanFigures :=
  let b := x.borrower
  match judge b with
  | .outside => .outside
  | .needs p => .needs p
  | .special n => .special ⟨n,n⟩
  | .ordinary n =>
    if b.debts.length != x.principalEarningsByDebt.length then .needs checkSplit
    else match (b.debts.zip x.principalEarningsByDebt).mapM (fun (d,p) => interestPart d p) with
      | none => .needs checkSplit
      | some ds => match judge {b with debts := ds} with
        | .ordinary k => .ordinary ⟨n,k⟩
        | .needs p => .needs p
        | _ => .needs checkSplit

def runLoan := bothLoans IndependentLoan.runInterest
def predictLoan := bothLoans IndependentLoan.predictInterest

theorem agreeLoan (x : LoanFacts) (y : Outcome LoanFigures) :
    runLoan x = y ↔ y = predictLoan x := by
  rw [runLoan, predictLoan, funext IndependentLoan.interest_exact]
  exact eq_comm

def principalCase : LoanFacts := ⟨IndependentLoan.twoLoans true,[none,none]⟩

def mixedCase (p : Option Nat) : LoanFacts :=
  let debt := {account with
    paidInterestIncludingPaymentsOnBehalf := 2000, otherDeductionOrEmployer127 := 0}
  ⟨{employee 60000 with contributions := [], debts := [debt]},[p]⟩

def loanReadings := rule (fun x y => y = predictLoan x) runLoan agreeLoan principalCase

theorem loan_agrees (x : LoanFacts) : loanReadings.run x = predictLoan x :=
  (agreeLoan x _).mpr rfl

theorem principal_and_interest :
    runLoan principalCase = .ordinary ⟨1800,2000⟩ ∧
    runLoan {principalCase with borrower := IndependentLoan.twoLoans false} = .ordinary ⟨1800,2000⟩ ∧
    runLoan (mixedCase (some 120)) = .ordinary ⟨1800,1920⟩ ∧
    runLoan (mixedCase (some 0)) = .ordinary ⟨1800,1800⟩ ∧
    runLoan (mixedCase (some 201)) = .needs checkSplit ∧
    runLoan (mixedCase none) = .needs checkSplit := by decide +kernel

open CheckFederalSenior

/-- Whole-dollar returns. Aggregate the applicable lines of both Forms 2555
    on a joint return. Verify the foreign amounts and line 11b beforehand. -/
structure SeniorFacts where
  profile : Profile
  line11b : Int
  excludedPuertoRico : Nat
  form2555Line43 : Nat
  form2555Line44 : Nat
  form2555Line50 : Nat
  form4563Line15 : Nat
  deriving Repr, ToJson, FromJson

structure SeniorFigures where
  statutoryMagiDollars : Int
  scheduleMagiDollars : Int
  qualifyingSeniors : Nat
  statutoryDeductionCents : Nat
  line34OrZero : Nat
  line35OrZero : Nat
  line37 : Nat
  deriving Repr, DecidableEq, ToJson

-- Only AGI and the restored amounts are used. Normalize the supplied line
-- 11b to cents without subtracting the line 50 deduction a second time.
def seniorIncome (x : SeniorFacts) : Income :=
  ⟨x.line11b * 100, 0, x.form2555Line43 * 100, x.form4563Line15 * 100,
    x.excludedPuertoRico * 100⟩

def scheduleBase (x : SeniorFacts) :=
  scheduleMagi (seniorIncome x) ((x.form2555Line43 - x.form2555Line44) * 100)
    (x.form2555Line50 * 100)

theorem reconciliation (x : SeniorFacts) (h : x.form2555Line44 ≤ x.form2555Line43) :
    scheduleBase x - modified (seniorIncome x) =
      100 * ((x.form2555Line50 : Int) - x.form2555Line44) := by
  unfold scheduleBase scheduleMagi modified agi seniorIncome
  dsimp only
  omega

-- Schedule 1-A line 34 is a separate dollar entry, before lines 35 and 36.
def roundCut (excessCents : Nat) := (6 * excessCents + 5000) / 10000

theorem cut_by_remainder (n : Nat) :
    roundCut n = (6*n) / 10000 + if (6*n) % 10000 ≥ 5000 then 1 else 0 := by
  unfold roundCut
  split <;> omega

def check2555 := "Verify Forms 2555 lines 43 and 44 before using a nonnegative line 45."

def displaySenior (x : SeniorFacts) (a : Amount) (cut : Nat) : Outcome SeniorFigures :=
  if !profileOK x.profile then .needs missing
  else if x.form2555Line43 < x.form2555Line44 then .needs check2555
  else
    let legal := modified (seniorIncome x) / 100
    let formBase := scheduleBase x / 100
    if a.qualifyingSeniors == 0 then .special ⟨legal,formBase,0,0,0,0,0⟩
    else .ordinary ⟨legal,formBase,a.qualifyingSeniors,a.enhancedHundredthsOfCent / 100,
      cut,6000 - cut,a.qualifyingSeniors * (6000 - cut)⟩

def runSenior (x : SeniorFacts) :=
  displaySenior x (compute x.profile (seniorIncome x))
    (roundCut (scheduleBase x - IndependentSenior.threshold x.profile).toNat)

def predictSenior (x : SeniorFacts) :=
  let n := 6 * (scheduleBase x - IndependentSenior.threshold x.profile).toNat
  displaySenior x (IndependentSenior.assess x.profile (modified (seniorIncome x)))
    (n / 10000 + if n % 10000 ≥ 5000 then 1 else 0)

theorem agreeSenior (x : SeniorFacts) (y : Outcome SeniorFigures) :
    runSenior x = y ↔ y = predictSenior x := by
  simp only [runSenior,predictSenior,IndependentSenior.deduction,cut_by_remainder]
  exact eq_comm

def housingCase : SeniorFacts := ⟨IndependentSenior.filer,75000,0,0,0,10000,0⟩
def jointCase (dollars : Int) : SeniorFacts := ⟨couple,dollars,0,0,0,0,0⟩
def missingSpouse := {jointCase 150009 with profile := {couple with spouse := none}}

def seniorReadings := rule (fun x y => y = predictSenior x) runSenior agreeSenior housingCase

theorem senior_agrees (x : SeniorFacts) : seniorReadings.run x = predictSenior x :=
  (agreeSenior x _).mpr rfl

theorem housing_and_rounding :
    runSenior housingCase = .ordinary ⟨75000,85000,1,600000,600,5400,5400⟩ ∧
    runSenior (jointCase 150009) = .ordinary ⟨150009,150009,2,1199892,1,5999,11998⟩ ∧
    runSenior (jointCase 150025) = .ordinary ⟨150025,150025,2,1199700,2,5998,11996⟩ ∧
    runSenior (jointCase 250000) = .ordinary ⟨250000,250000,2,0,6000,0,0⟩ ∧
    runSenior missingSpouse = .needs missing ∧
    runSenior {housingCase with form2555Line44 := 1} = .needs check2555 := by decide +kernel

end TaxLaw.IndependentFederalAlternatives
