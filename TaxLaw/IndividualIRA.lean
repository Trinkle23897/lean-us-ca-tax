import TaxLaw.SourceReading
import TaxLaw.PersonalChecks

namespace TaxLaw.Adjustment
open SourceReading TaxCode.Individual Lean

structure Deposit where
  for2025 : Bool
  date : Date
  activeParticipant : Bool
  traditional : Nat
  nondeductibleDesignated : Nat
  roth : Nat
  deriving Repr, ToJson, FromJson

def paid (p : Deposit) := p.traditional+p.roth

def timely (p : Deposit) (deadline : Date) :=
  p.for2025 && p.date.valid && deadline.valid && p.date.stamp ≥ 20250101 &&
    p.date.stamp ≤ deadline.stamp && p.nondeductibleDesignated ≤ p.traditional

structure Person where
  contribution : Deposit
  spouseActive : Bool
  age : Nat
  compensation : Nat
  spouseCompensation : Nat
  spouseTotal : Nat
  filing : Filing
  livedApart : Bool
  magi : Int
  deadlineWithoutExtensions : Date

def coverage (x : Person) : A.Coverage :=
  if x.contribution.activeParticipant then .self else if x.spouseActive then .spouseOnly else .none

def compensationLimit (x : Person) : Nat :=
  x.compensation + if x.filing == .mfj && x.compensation < x.spouseCompensation then
    x.spouseCompensation - x.spouseTotal else 0

def maximum (x : Person) := min (A.iraDollarLimit x.age).toNat (compensationLimit x)

def phase (x : Person) : Nat :=
  let c := coverage x
  match A.iraApplicableAmountIRS x.filing x.livedApart c with
  | none => (A.iraDollarLimit x.age).toNat
  | some l => (A.reducedLimit (A.iraDollarLimit x.age) (x.magi-l) (A.iraRangeIRS x.filing c)).toNat

structure Limit where
  atBothIRAs : Nat
  afterWorkPlanTest : Nat
  deductible : Nat
  toBasis : Nat
  deriving DecidableEq, Repr, ToJson

def admissible (x : Person) :=
  timely x.contribution x.deadlineWithoutExtensions && paid x.contribution ≤ maximum x

def ira (x : Person) : Limit :=
  let p := x.contribution
  let top := min (phase x) (maximum x)
  let d := min (p.traditional-p.nondeductibleDesignated) top
  ⟨maximum x,top,d,p.traditional-d⟩

theorem per_owner (x : Person) :
    let d := ira x
    d.deductible + d.toBasis = x.contribution.traditional ∧
    d.deductible ≤ phase x ∧ d.deductible ≤ compensationLimit x := by
  simp only [ira,maximum]; omega

theorem spouse_residual (x : Person) (m : x.filing = .mfj)
    (l : x.compensation < x.spouseCompensation) (h : x.spouseTotal ≤ x.spouseCompensation) :
    compensationLimit x + x.spouseTotal = x.compensation+x.spouseCompensation := by
  simp [compensationLimit,m,l]; omega

def traditional : Article "US:219" := ⟨direct admissible ira⟩

inductive CompensationLimit where
  | ira219 | selfMedical162l | selfDeferral404

def compensationCA : Article "CA:17203" :=
  ⟨direct (fun _ : CompensationLimit × Nat => true) Prod.snd⟩

structure Interest where
  owesEligibleLoanIncludingRefinancing : Bool
  solelyForEligibleStudentAndSchool : Bool
  selfSpouseOrDependentAtBorrowing : Bool
  paidWithinReasonablePeriod : Bool
  relatedPartyOrEmployerPlan : Bool
  interestPaid : Nat
  otherDeductibleOrExcluded127 : Nat
  earningsFrom529LoanRepayment : Nat
  deriving Repr, ToJson, FromJson

def qualifying (v : Interest) :=
  v.owesEligibleLoanIncludingRefinancing && v.solelyForEligibleStudentAndSchool &&
  v.selfSpouseOrDependentAtBorrowing && v.paidWithinReasonablePeriod && !v.relatedPartyOrEmployerPlan

def amount (v : Interest) :=
  if qualifying v then v.interestPaid-v.otherDeductibleOrExcluded127-v.earningsFrom529LoanRepayment else 0

def student (h : Household) (v : Interest) (magi : Int) : Int :=
  LoanRounding.forHousehold {h with studentLoanInterest := amount v} magi

theorem no_double_spending (v : Interest) :
    amount v ≤ v.interestPaid-v.otherDeductibleOrExcluded127-v.earningsFrom529LoanRepayment := by
  unfold amount; split <;> omega

theorem declining_interest (h : Household) (v : Interest) (a b : Int) (l : a ≤ b) :
    student h v b ≤ student h v a := LoanRounding.household_decreasing _ l

def studentInterest : Article "US:221" := ⟨direct
  (fun x : Household × Interest × Int => qualifying x.2.1)
  (fun x => student x.1 x.2.1 x.2.2)⟩

def educationCoordination : Article "CA:17201.7" :=
  ⟨direct (fun _ : Nat × Nat => true) (fun (pre,excluded529Earnings) => pre-excluded529Earnings)⟩

end TaxLaw.Adjustment
