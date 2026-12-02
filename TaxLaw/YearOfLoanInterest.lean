import TaxLaw.ReadingGroup
import TaxLaw.IRAandStudent
namespace TaxLaw.AnnualTaxLaw
open Lean
open TaxCode.Individual
open Adjustment (Interest qualifying annualInterest pre529)

def loanBorn (v : Adjustment.Interest) :=
  v.owesEligibleLoanIncludingRefinancing ∧ v.solelyForEligibleStudentAndSchool ∧
    v.selfSpouseOrDependentAtBorrowing ∧ v.paidWithinReasonablePeriod ∧
    ¬v.relatedPartyOrEmployerPlan

theorem before_education_withdrawal (v : Adjustment.Interest) (k : Nat) :
    some (pre529 v) = some k ↔
    (loanBorn v ∧ k = v.interestPaid - v.otherDeductibleOrExcluded127) ∨
    (¬loanBorn v ∧ k = 0) := by
  simp [pre529,loanBorn,qualifying]; grind

def netYear (xs : List Adjustment.Interest) (k : Nat) :=
  let eligible := (xs.map pre529).sum
  let earnings := (xs.map Adjustment.Interest.earningsFrom529LoanRepayment).sum
  k + min earnings eligible = eligible

theorem through_other_loans (xs : List Adjustment.Interest) (k : Nat) :
    some (annualInterest xs) = some k ↔ netYear xs k := by
  simp [annualInterest,netYear]; omega

theorem one_loan_as_before (x : Adjustment.Interest) :
    annualInterest [x] = Adjustment.amount x := by
  by_cases h : qualifying x <;> simp [annualInterest,pre529,Adjustment.amount,h]

structure LoansThisYear where
  filing : Filing
  dependentDeductionAllowedToAnother : Bool
  magi : Int
  accounts : List Adjustment.Interest
  deriving Repr, ToJson, FromJson

def loanForm (x : LoansThisYear) :=
  LoanRounding.forHousehold {California.Examples.worker with
      filing := x.filing, canBeClaimedAsDependent := x.dependentDeductionAllowedToAnother,
      studentLoanInterest := annualInterest x.accounts} x.magi

def AfterPhase (x : LoansThisYear) (v : Int) :=
  let w := if x.filing = .mfj then (2 : Int) else 1
  let gap := x.magi-85000*w
  let base := min 2500 (annualInterest x.accounts : Int)
  let zero := x.filing = .mfs ∨ x.dependentDeductionAllowedToAnother ∨ 15000*w ≤ gap
  (zero → v=0) ∧ (¬zero ∧ gap≤0 → v=base) ∧
  (¬zero ∧ 0<gap → v = roundDollar (base*(15000*w-gap)) (15000*w))

private theorem phaseAmount (n : Nat) (start w m : Int) (hw : w = 15000 ∨ w = 30000) :
    LoanRounding.amount n start w m =
      if m ≤ start then min 2500 (n : Int)
      else if start+w ≤ m then 0 else roundDollar (min 2500 (n : Int) * (w - (m-start))) w := by
  have cap : max 0 (min (n : Int) 2500) = min 2500 (n : Int) := by omega
  simp only [LoanRounding.amount, A.studentLoanCap, cap]
  split
  · rw [show min w (max 0 (m-start)) = 0 by omega]
    rcases hw with rfl | rfl <;> simp [roundDollar] <;> omega
  split
  · rw [show min w (max 0 (m-start)) = w by omega]
    rcases hw with rfl | rfl <;> simp [roundDollar]
  · rw [show min w (max 0 (m-start)) = m-start by omega]

theorem annual_after_prior_adjustments (x : LoansThisYear) (v : Int) :
    some (loanForm x) = some v ↔ AfterPhase x v := by
  cases f : x.filing <;> cases d : x.dependentDeductionAllowedToAnother <;>
    simp [loanForm,AfterPhase,LoanRounding.forHousehold,A.studentLoanPhase,phaseAmount,d,f] <;> grind

def loanTwo (paydown : Nat) : List Adjustment.Interest :=
   [⟨true,true,true,true,false,2100,0,0⟩,⟨true,true,true,true,false,0,0,paydown⟩]

def payingTwo (paydown : Nat) : LoansThisYear := ⟨.single,false,92500,loanTwo paydown⟩
def mutualLoans (paydown : Nat) : Adjustment.Adjustments :=
   {Adjustment.combined true with loans:=loanTwo paydown}
end TaxLaw.AnnualTaxLaw
