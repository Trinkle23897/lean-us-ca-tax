import TaxLaw.CheckFederalMarriage
import TaxLaw.HousingAndEducationInterest

namespace TaxLaw.CheckWorksheetEducation
open Lean StatutoryCheck IncomeDeductionsLaw TaxCode.Individual

/-! 2025 Schedule 1, line 21. Describe the fraction of interest retained
    independently of the tax program's reduction. In a whole-dollar return
    that rounds the reduction at line 8, half-dollar ties in the remainder
    round down. Line 7 here uses the full ratio. -/

def width (joint : Bool) : Int := if joint then 30000 else 15000
def upper (joint : Bool) : Int := if joint then 200000 else 100000

def Retained (joint : Bool) (interest : Nat) (magi : Int) (d : Nat) :=
  let w := width joint
  let cap : Int := min interest 2500
  let remaining := cap * min w (max 0 (upper joint - magi))
  (2 * (d : Int) - 1) * w < 2 * remaining ∧ 2 * remaining ≤ (2 * (d : Int) + 1) * w

theorem schedule1 (j : Bool) (interest : Nat) (m : Int) (d : Nat) :
    (A.studentLoanCore interest (upper j - width j) (width j) m).toNat = d ↔
      Retained j interest m d := by
  have bounds := A.studentLoanCore_bounds (interest : Int) (upper j - width j) (width j) m
    (by cases j <;> decide)
  unfold Retained A.studentLoanCore A.studentLoanCap at *
  dsimp only at *
  have nonneg : max 0 (min (interest : Int) 2500) = min (interest : Int) 2500 := by omega
  generalize hcap : min (interest : Int) 2500 = cap at *
  simp only [nonneg] at bounds ⊢
  by_cases low : m ≤ upper j - width j
  · have h : min (width j) (max 0 (upper j - m)) = width j := by omega
    simp only [ite_eq_left (show m - (upper j - width j) ≤ 0 by omega), h] at *
    cases j <;> simp only [width, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  · have pos : ¬ (m - (upper j - width j) ≤ 0) := by omega
    simp only [ite_eq_right pos] at *
    by_cases high : upper j ≤ m
    · have h : min (width j) (max 0 (upper j - m)) = 0 := by cases j <;> simp [width] <;> omega
      simp only [ite_eq_left (show width j ≤ m - (upper j - width j) by omega), h] at *
      cases j <;> simp only [width, Bool.false_eq_true, ↓reduceIte] at * <;> omega
    · have h : min (width j) (max 0 (upper j - m)) = upper j - m := by omega
      have rest : cap * (upper j - m) = cap * width j - cap * (m - (upper j - width j)) := by
        rw [← Int.mul_sub]
        congr 1
        omega
      simp only [ite_eq_right (show ¬(width j ≤ m - (upper j - width j)) by omega),
        h, rest, roundDollar] at *
      cases j <;> simp only [width, Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- One distinct original education expense. Day 0 is the start of the
    academic period. Outside the safe harbors use the relevant facts and
    circumstances. Missing that finding is different from a denial. -/
inductive Timing where
  | federalProgram
  | academicPeriod (lastDay : Nat) (disbursedOn : Int) (otherwiseReasonable : Option Bool)
  | other (reasonable : Option Bool)
  deriving Repr, ToJson, FromJson

def timely : Timing → Option Bool
  | .federalProgram => some true
  | .academicPeriod last sent finding =>
    if -90 ≤ sent ∧ sent ≤ (last : Int) + 90 then some true else finding
  | .other value => value

theorem academic_days (last : Nat) (sent : Int) (prior : Option Bool) :
    timely (.academicPeriod last sent prior) = some true ↔
      (0 ≤ sent + 90 ∧ sent - 90 ≤ (last : Int)) ∨ prior = some true := by
  unfold timely
  split <;> grind

inductive Institution where
  | section25Af2 | clinicalInternshipOrResidency221d2 | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Student where
  | borrower | spouseWhenBorrowed | dependentUnder221d3 | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Expense where
  institution : Institution
  student : Student
  enrolledForCredential : Bool
  courseLoad : Nat
  normalFullLoad : Nat
  costOfAttendance : Nat
  excluded127_135_529_530 : Nat
  otherAssistance25g2 : Nat
  principalApplied : Nat
  timing : Timing
  deriving Repr, ToJson, FromJson

def qualifies (e : Expense) :=
  e.institution != .other && e.student != .other && e.enrolledForCredential &&
    0 < e.normalFullLoad && 2 * e.courseLoad ≥ e.normalFullLoad &&
    0 < e.principalApplied &&
    e.principalApplied ≤ e.costOfAttendance - e.excluded127_135_529_530 - e.otherAssistance25g2

def Fits (e : Expense) :=
  (e.institution = .section25Af2 ∨ e.institution = .clinicalInternshipOrResidency221d2) ∧
  (e.student = .borrower ∨ e.student = .spouseWhenBorrowed ∨ e.student = .dependentUnder221d3) ∧
  e.enrolledForCredential ∧ 0 < e.normalFullLoad ∧
  (e.normalFullLoad + 1) / 2 ≤ e.courseLoad ∧ 0 < e.principalApplied ∧
  e.principalApplied + e.excluded127_135_529_530 + e.otherAssistance25g2 ≤ e.costOfAttendance

theorem qualified_expenses (e : Expense) : qualifies e = true ↔ Fits e := by
  have h : e.institution ≠ .other ↔
      e.institution = .section25Af2 ∨ e.institution = .clinicalInternshipOrResidency221d2 := by
    cases e.institution <;> simp
  have s : e.student ≠ .other ↔
      e.student = .borrower ∨ e.student = .spouseWhenBorrowed ∨ e.student = .dependentUnder221d3 := by
    cases e.student <;> simp
  simp only [Fits, qualifies, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ← h, ← s]
  grind

inductive Use where
  | educationOnly | soleRefinancingOrConsolidation | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- For a consolidation include the original expenses of every source
    loan. Classify diversion of proceeds or use of a disqualified
    predecessor loan as other. Amounts are annual whole dollars. -/
structure Debt where
  legallyOwesInterest : Bool
  useOfProceeds : Use
  barredBy267_707_72 : Bool
  origins : List Expense
  paidInterestIncludingPaymentsOnBehalf : Nat
  otherDeductionOrEmployer127 : Nat
  excluded529RepaymentEarnings : Nat
  deriving Repr, ToJson, FromJson

def possible (d : Debt) :=
  d.legallyOwesInterest && d.useOfProceeds != .other && !d.barredBy267_707_72 &&
    d.origins.all (fun e => qualifies e && timely e.timing != some false)

def incomplete (d : Debt) :=
  possible d && (d.origins.isEmpty || d.origins.any (fun e => (timely e.timing).isNone))

def admitted (d : Debt) := possible d && !incomplete d

def Qualified (d : Debt) :=
  d.legallyOwesInterest ∧ d.useOfProceeds ≠ .other ∧ ¬d.barredBy267_707_72 ∧
  d.origins ≠ [] ∧ ∀ e ∈ d.origins, Fits e ∧ timely e.timing = some true

theorem every_source (d : Debt) : admitted d = true ↔ Qualified d := by
  have h (v : Option Bool) : v = some true ↔ v ≠ some false ∧ v ≠ none := by
    cases v with
    | none => simp
    | some b => cases b <;> simp
  simp [admitted, incomplete, possible, Qualified, qualified_expenses, h]
  grind

/-- Feed the existing §221 calculation only accounts whose original
    use, timing and creditor restrictions have been established. -/
def reported (d : Debt) : Adjustment.Interest :=
  ⟨d.legallyOwesInterest, d.useOfProceeds != .other && d.origins.all qualifies,
    d.origins.all (fun e => e.student != .other),
    d.origins.all (fun e => timely e.timing == some true), d.barredBy267_707_72,
    d.paidInterestIncludingPaymentsOnBehalf, d.otherDeductionOrEmployer127,
    d.excluded529RepaymentEarnings⟩

theorem accepted_account (d : Debt) (known : admitted d) :
    Adjustment.qualifying (reported d) := by
  obtain ⟨owes,useCase,bar,_,h⟩ := (every_source d).mp known
  have a : d.origins.all qualifies := List.all_eq_true.mpr
    (fun e m => (qualified_expenses e).mpr (h e m).1)
  have b : d.origins.all (fun e => e.student != .other) := by
    apply List.all_eq_true.mpr
    intro e m
    obtain self | spouse | dependent := (h e m).1.2.1 <;> simp [*]
  have c : d.origins.all (fun e => timely e.timing == some true) := by
    apply List.all_eq_true.mpr
    intro e m
    simp [(h e m).2]
  simp [Adjustment.qualifying, reported, owes, useCase, bar, a, b, c]

def net (ds : List Debt) :=
  Adjustment.annualInterest ((ds.filter admitted).map reported)

theorem payments_across_accounts (ds : List Debt) :
    let qs := ds.filter admitted
    net ds + min ((qs.map Debt.excluded529RepaymentEarnings).sum)
        ((qs.map (fun d => d.paidInterestIncludingPaymentsOnBehalf - d.otherDeductionOrEmployer127)).sum) =
      (qs.map (fun d => d.paidInterestIncludingPaymentsOnBehalf - d.otherDeductionOrEmployer127)).sum := by
  let qs := ds.filter admitted
  have eligible : (qs.map (Adjustment.pre529 ∘ reported)) = (qs.map (fun d =>
      d.paidInterestIncludingPaymentsOnBehalf - d.otherDeductionOrEmployer127)) := by
    apply List.map_congr_left
    intro d hd
    have ok := accepted_account d (List.mem_filter.mp hd).2
    simp only [Function.comp_apply, Adjustment.pre529, ok, ↓reduceIte]
    rfl
  have excluded : qs.map (Adjustment.Interest.earningsFrom529LoanRepayment ∘ reported) =
      qs.map Debt.excluded529RepaymentEarnings := rfl
  unfold qs at eligible excluded
  simp only [net, Adjustment.annualInterest,List.map_map,eligible,excluded]
  omega

def toDebt (d : Debt) : StudentDebt :=
  ⟨reported d, (d.origins.map Expense.costOfAttendance).sum,
    (d.origins.map Expense.excluded127_135_529_530).sum, (d.origins.map Expense.otherAssistance25g2).sum,
    (d.origins.map Expense.principalApplied).sum, d.useOfProceeds == .soleRefinancingOrConsolidation⟩

private theorem cost_total (xs : List Expense) (all : ∀ e ∈ xs, Fits e) :
    (xs ≠ [] → 0 < (xs.map Expense.principalApplied).sum) ∧
    (xs.map Expense.principalApplied).sum + (xs.map Expense.excluded127_135_529_530).sum +
      (xs.map Expense.otherAssistance25g2).sum ≤ (xs.map Expense.costOfAttendance).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have a := all e (by simp)
    have b := ih (fun x hx => all x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Fits] at *
    omega

theorem original_receives_qualified_loans (d : Debt) (ok : admitted d) :
    financed221 (toDebt d) := by
  obtain ⟨_,_,_,full,h⟩ := (every_source d).mp ok
  obtain ⟨positive,bound⟩ := cost_total d.origins (fun x hx => (h x hx).1)
  have hp := positive full
  simp only [financed221, costs221, toDebt, Bool.and_eq_true]
  exact ⟨⟨accepted_account d ok, decide_eq_true hp⟩, decide_eq_true (by omega)⟩

structure Borrower where
  household : CheckFederalMarriage.Household
  filing : Filing
  claimedByAnother : Bool
  beforeIRAAndForeignExclusions : Int
  contributions : List Contribution219
  debts : List Debt
  deriving Repr, ToJson, FromJson

def form (q : Borrower) : Borrower221 :=
  ⟨2025, q.filing, q.claimedByAnother, q.beforeIRAAndForeignExclusions,
    q.contributions, (q.debts.filter admitted).map toDebt⟩

theorem form_matches (q : Borrower) : annualEligibleLoanInterest (form q) = net q.debts := by
  have keep : ((form q).loans.filter financed221) = (form q).loans := by
    apply List.filter_eq_self.mpr
    intro l hl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hl
    exact original_receives_qualified_loans d (List.mem_filter.mp hd).2
  simp only [annualEligibleLoanInterest, keep]
  simp only [net, form, List.map_map]
  rfl

def familyOK (q : Borrower) :=
  let h := q.household
  CheckFederalMarriage.datesOK h &&
    (if h.unionAtMeasurement == .marriage then h.separateReturn == (q.filing != .mfj)
     else q.filing != .mfj && q.filing != .mfs)

def barred (q : Borrower) :=
  q.claimedByAnother || q.filing == .mfs ||
    (q.filing != .mfj && q.household.unionAtMeasurement == .marriage &&
      !CheckFederalMarriage.livedApart q.household)

def Excluded (q : Borrower) :=
  (q.claimedByAnother ∨ q.filing = .mfs) ∨
    (q.household.unionAtMeasurement = .marriage ∧ ¬CheckFederalMarriage.conditionsB q.household ∧
      q.filing ≠ .mfj)

theorem household_bar (q : Borrower) : barred q = true ↔ Excluded q := by
  simp [barred, Excluded, ← CheckFederalMarriage.apart_exact]
  grind

def familyReview : Outcome Nat := .needs "Reconcile marriage, household dates and joint filing."
def loanReview : Outcome Nat := .needs "Identify all source loans and resolve payment timing outside the safe harbors."
def iraReview : Outcome Nat := .needs "Reconcile the section 219 contribution years and filing statuses."

def run (q : Borrower) : Outcome Nat :=
  if !familyOK q then familyReview
  else if barred q then .special 0
  else if q.debts.any incomplete then loanReview
  else match interest221 (form q) with
    | none => iraReview
    | some d => .ordinary d

def Law (q : Borrower) (y : Outcome Nat) :=
  if ¬familyOK q then y = familyReview
  else if barred q then y = .special 0
  else if q.debts.any incomplete then y = loanReview
  else (magiLoan (form q) = none ∧ y = iraReview) ∨
    ∃ income d, magiLoan (form q) = some income ∧
      Retained (q.filing == .mfj) (net q.debts) income d ∧ y = .ordinary d

theorem annual_deduction (q : Borrower) (y : Outcome Nat) : run q = y ↔ Law q y := by
  unfold run Law
  cases familyOK q
  · simp only [Bool.not_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    exact eq_comm
  simp only [Bool.not_true, Bool.false_eq_true, not_true_eq_false, ↓reduceIte]
  by_cases blocked : barred q = true
  · simp only [blocked, ↓reduceIte]
    exact eq_comm
  have permitted : ¬(q.claimedByAnother ∨ q.filing = .mfs) :=
    fun a => blocked ((household_bar q).mpr (.inl a))
  simp only [blocked, Bool.false_eq_true, ↓reduceIte]
  by_cases unknown : q.debts.any incomplete = true
  · simp only [unknown, ↓reduceIte]
    exact eq_comm
  simp only [unknown, Bool.false_eq_true, ↓reduceIte]
  have hy : (form q).year = 2025 := rfl
  have hf : (form q).filing = q.filing := rfl
  have hc : (form q).claimedByAnother = q.claimedByAnother := rfl
  have hs : ((loanThreshold (form q) : Nat) : Int) =
      upper (q.filing == .mfj) - width (q.filing == .mfj) := by
    cases h : q.filing <;> simp [loanThreshold, upper, width, hy, hf, h]
  have hr : ((loanRange (form q) : Nat) : Int) = width (q.filing == .mfj) := by
    cases h : q.filing <;> simp [loanRange, width, hf, h]
  simp only [interest221, hy, hf, hc, Bool.or_eq_true, beq_iff_eq, permitted, ↓reduceIte,
    form_matches, hs, hr, ← schedule1]
  cases magiLoan (form q) <;> simp [eq_comm]

def period : Expense :=
  ⟨.section25Af2,.borrower,true,6,12,40000,2000,1000,36000,.academicPeriod 120 (-90) none⟩

def account : Debt :=
  ⟨true,.educationOnly,false,[period],2800,100,200⟩

def family (joined : Bool) : CheckFederalMarriage.Household :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,none, if joined then .marriage else .noMarriage,
    false,true,200000,0,if joined then 184 else 0,[]⟩

def employee (wages : Nat) : Borrower :=
  let ira : Contribution219 :=
    { year := 2025, filing := .single, ageAtClose := 50, amounts := [(.wages,wages)],
      covered := [.qualified401aAnd501], magiAfter86And469 := wages, paid := 8000,
      paidOn := ⟨2026,4,15⟩, originalReturnDeadline := ⟨2026,4,15⟩ }
  ⟨family false,.single,false,wages,[ira],[account]⟩

def studentInterest := rule Law run annual_deduction (employee 86000)

theorem ira_and_interest :
    magiLoan (form (employee 86000)) = some 83600 ∧
    magiLoan (form (employee 85000)) = some 81800 ∧
    run (employee 86000) = .ordinary 2500 ∧ run (employee 85000) = .ordinary 2500 ∧
    run {employee 86000 with contributions := []} = .ordinary 2333 ∧
    run (employee 87000) = .ordinary 2433 ∧
    run {employee 86000 with contributions := [activeIRA 86000]} = iraReview :=
  by decide +kernel

def joint (magi : Int) : Borrower :=
  ⟨family true,.mfj,false,magi,[],[account]⟩

theorem form21_edges :
    run (joint 170000) = .ordinary 2500 ∧ run (joint 170006) = .ordinary 2499 ∧
    run (joint 185000) = .ordinary 1250 ∧ run (joint 200000) = .ordinary 0 ∧
    run {joint 0 with filing := .mfs, household := {family true with separateReturn := true}} = .special 0 ∧
    run {employee 85000 with claimedByAnother := true} = .special 0 :=
  by decide +kernel

theorem unmarried_when_living_apart :
    let q := { joint 85000 with filing := .hoh, household := CheckFederalMarriage.released }
    run q = .ordinary 2500 ∧
    run {q with household := {q.household with spouseMemberDaysInLastSixMonths := 1}} = .special 0 ∧
    run {q with household := {q.household with separateReturn := false}} = familyReview := by
  decide +kernel

def refinanced (second : Expense) : Borrower :=
  {joint 100000 with debts :=
    [{account with useOfProceeds := .soleRefinancingOrConsolidation, origins := [period,second]}]}

theorem all_origins_and_ninety_days :
    let e := {period with student := .spouseWhenBorrowed, principalApplied := 37000}
    run (refinanced {e with timing := .academicPeriod 120 210 none}) = .ordinary 2500 ∧
    run (refinanced {e with timing := .academicPeriod 120 211 none}) = loanReview ∧
    run (refinanced {e with timing := .academicPeriod 120 211 (some true)}) = .ordinary 2500 ∧
    run (refinanced {e with courseLoad := 5}) = .ordinary 0 ∧
    run (refinanced {e with principalApplied := 37001}) = .ordinary 0 :=
  by decide +kernel

theorem qtp_repayment_before_cap :
    let first := {account with
      paidInterestIncludingPaymentsOnBehalf := 2600, otherDeductionOrEmployer127 := 0,
      excluded529RepaymentEarnings := 0}
    let second := {account with
      paidInterestIncludingPaymentsOnBehalf := 0, otherDeductionOrEmployer127 := 0}
    run {joint 170000 with debts := [first,second]} = .ordinary 2400 ∧
    run {joint 170000 with debts := [{first with barredBy267_707_72 := true}]} = .ordinary 0 :=
  by decide +kernel

end TaxLaw.CheckWorksheetEducation
