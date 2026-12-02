import TaxLaw.CheckWorksheetEducation

namespace TaxLaw.IndependentLoan
open StatutoryCheck CheckWorksheetEducation IncomeDeductionsLaw TaxCode.Individual

/-- §221(d) defines the education debt used in §529(c)(9). The obligation
    to pay interest is a separate test for claiming the §221(a) deduction.
    All accounts are the taxpayer's own debts, each entered just once. -/
def sources (d : Debt) : Option Bool :=
  if d.useOfProceeds == .other || d.barredBy267_707_72 ||
      !d.origins.all (fun e => qualifies e && timely e.timing != some false) then some false
  else if d.origins.isEmpty || d.origins.any (fun e => (timely e.timing).isNone) then none
  else some true

theorem interest_debt (d : Debt) :
    admitted d = (d.legallyOwesInterest && sources d == some true) := by
  simp only [admitted, possible, incomplete, sources]
  grind

def principalOnly (d : Debt) := !d.legallyOwesInterest && 0 < d.excluded529RepaymentEarnings

def openAccount (d : Debt) :=
  (d.legallyOwesInterest || 0 < d.excluded529RepaymentEarnings) && (sources d).isNone

def additional (d : Debt) := principalOnly d && sources d == some true

theorem separate_accounts (d : Debt) :
    additional d = true → admitted d = false := by
  simp only [interest_debt, additional, principalOnly]
  grind

/-- §221(e)(1) offsets the sum from all qualified repayments, before the cap. -/
def pre529 (ds : List Debt) :=
  ((ds.filter admitted).map fun d =>
    d.paidInterestIncludingPaymentsOnBehalf - d.otherDeductionOrEmployer127).sum

def earnings (ds : List Debt) (test : Debt → Bool) :=
  ((ds.filter test).map Debt.excluded529RepaymentEarnings).sum

theorem prior_net (ds : List Debt) : net ds = pre529 ds - earnings ds admitted := by
  have h := payments_across_accounts ds
  change net ds + min (earnings ds admitted) (pre529 ds) = pre529 ds at h
  omega

theorem all_qualified_repayments (ds : List Debt) :
    earnings ds (fun d => sources d == some true) =
      earnings ds admitted + earnings ds additional := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    unfold earnings at *
    simp only [List.filter_cons, interest_debt, additional, principalOnly]
    by_cases o : d.legallyOwesInterest = true <;>
      by_cases q : sources d = some true <;>
      by_cases h : 0 < d.excluded529RepaymentEarnings <;> simp [o,q,h] <;> omega

/-- Determine the retained amount by dividing into whole dollars and a remainder. -/
def finalDollars (j : Bool) (n : Nat) (m : Int) : Nat :=
  let r := retainedNumerator j n m
  (r / width j).toNat + if 2 * (r % width j) ≥ width j then 1 else 0

theorem kept_amount (j : Bool) (n : Nat) (m : Int) (d : Nat) (h : Retained j n m d) :
    finalDollars j n m = d := by
  have w : 0 ≤ width j := by cases j <;> decide
  have hn : 0 ≤ retainedNumerator j n m := Int.mul_nonneg (by omega) (by omega)
  unfold finalDollars Retained at *
  generalize retainedNumerator j n m = r at *
  cases j <;> simp only [width, Bool.false_eq_true, ↓reduceIte] at * <;> split <;> omega

theorem rounded_amount (j : Bool) (n : Nat) (m : Int) :
    (LoanRounding.amount n (upper j - width j) (width j) m).toNat = finalDollars j n m :=
  (kept_amount j n m _ ((schedule1 j n m _).mp rfl)).symm

/-- Compare with the bundled implementation, which rounded the reduction first. -/
theorem earlier_rounding (j : Bool) (interest : Nat) (m : Int) :
    (A.studentLoanCore interest (upper j - width j) (width j) m).toNat =
      ((2 * retainedNumerator j interest m + width j - 1) / (2 * width j)).toNat := by
  have bounds := A.studentLoanCore_bounds (interest : Int) (upper j - width j) (width j) m
    (by cases j <;> decide)
  unfold retainedNumerator A.studentLoanCore A.studentLoanCap at *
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

theorem exact_half_only (j : Bool) (n : Nat) (m : Int) :
    finalDollars j n m = (A.studentLoanCore n (upper j - width j) (width j) m).toNat +
      if 2 * (retainedNumerator j n m % width j) = width j then 1 else 0 := by
  have w : 0 ≤ width j := by cases j <;> decide
  have hn : 0 ≤ retainedNumerator j n m := Int.mul_nonneg (by omega) (by omega)
  rw [earlier_rounding]
  unfold finalDollars
  generalize retainedNumerator j n m = r at *
  cases j <;> simp [width] <;> split <;> split <;> omega

theorem household_amount (h : TaxCode.Individual.Household) (n : Nat) (m : Int)
    (netInterest : h.studentLoanInterest = n) :
    (LoanRounding.forHousehold h m).toNat =
      if h.canBeClaimedAsDependent || h.filing == .mfs then 0
      else finalDollars (h.filing == .mfj) n m := by
  have single := rounded_amount false n m
  have joined := rounded_amount true n m
  simp [width, upper] at single joined
  cases dep : h.canBeClaimedAsDependent <;> cases status : h.filing <;>
    simp [LoanRounding.forHousehold, A.studentLoanPhase, dep, status, netInterest, single, joined] <;> rfl

/-- Households, terms of the educational expenses, the §219 computation
    and unresolved timing conditions come from the corresponding determinations. -/
def predict (q : Borrower) (allRepayments : Bool) : Outcome Nat :=
  if !familyOK q then familyReview
  else if barred q then .special 0
  else if q.debts.any (if allRepayments then openAccount else incomplete) then loanReview
  else match magiLoan (form q) with
    | none => iraReview
    | some m =>
      let test := if allRepayments then (fun d => sources d == some true) else admitted
      let interest := pre529 q.debts - earnings q.debts test
      .ordinary (finalDollars (q.filing == .mfj) interest m)

def predictPrior (q : Borrower) := predict q false
def predictInterest (q : Borrower) := predict q true

theorem prior_rule_agrees (q : Borrower) : studentInterest.run q = predictPrior q := by
  change CheckWorksheetEducation.run q = _
  have h := (annual_deduction q _).mp rfl
  unfold Law at h
  unfold predictPrior predict
  by_cases family : familyOK q = true
  · by_cases bar : barred q = true
    · simpa [family, bar] using h
    by_cases uncertain : q.debts.any incomplete = true
    · simpa [family, bar, uncertain] using h
    simp only [family, bar, uncertain, Bool.not_true, Bool.false_eq_true, not_true_eq_false, ↓reduceIte] at h ⊢
    rcases h with ⟨m, h⟩ | ⟨m,d,hm,hd,h⟩
    · simpa [m] using h
    · simpa [hm, ←prior_net, kept_amount _ _ _ _ hd] using h
  · simpa [family] using h

def runInterest (q : Borrower) : Outcome Nat :=
  if !familyOK q then familyReview
  else if barred q then .special 0
  else if q.debts.any openAccount then loanReview
  else match magiLoan (form q) with
    | none => iraReview
    | some m =>
      let n := net q.debts - earnings q.debts additional
      let j := q.filing == .mfj
      .ordinary (LoanRounding.amount n (upper j - width j) (width j) m).toNat

theorem interest_exact (q : Borrower) : runInterest q = predictInterest q := by
  simp only [predictInterest, predict, runInterest, ↓reduceIte, rounded_amount, prior_net,
    all_qualified_repayments, Nat.sub_sub]

def law (q : Borrower) (y : Outcome Nat) := y = predictInterest q

theorem interest_agrees (q : Borrower) (y : Outcome Nat) : runInterest q = y ↔ law q y := by
  rw [interest_exact]
  exact eq_comm

def educationInterest : Rule := rule law runInterest interest_agrees (employee 86000)

theorem new_rule_agrees (q : Borrower) : educationInterest.run q = predictInterest q :=
  interest_exact q

theorem prior_accounts (ds : List Debt) (known : ∀ d ∈ ds, principalOnly d = false) :
    ds.any openAccount = ds.any incomplete ∧ earnings ds additional = 0 := by
  induction ds with
  | nil => simp [earnings]
  | cons d rest ih =>
    have head := known d (by simp)
    obtain ⟨hd, he⟩ := ih (fun x m => known x (by simp [m]))
    have hc : openAccount d = incomplete d := by
      simp only [openAccount, sources, incomplete, possible, principalOnly] at head ⊢
      grind
    have skip : additional d = false := by simp [additional, head]
    constructor
    · simp [hc, hd]
    · simpa [earnings, skip] using he

theorem preserves_prior_run (q : Borrower) (h : ∀ d ∈ q.debts, principalOnly d = false) :
    educationInterest.run q = studentInterest.run q := by
  obtain ⟨hd, he⟩ := prior_accounts q.debts h
  rw [new_rule_agrees, prior_rule_agrees]
  simp only [predictInterest, predictPrior, predict, Bool.false_eq_true, ↓reduceIte,
    hd, all_qualified_repayments, he, Nat.add_zero]
  rfl

def twoLoans (owesInterest : Bool) : Borrower :=
  let first := {account with
    paidInterestIncludingPaymentsOnBehalf := 2000,
    excluded529RepaymentEarnings := 0, otherDeductionOrEmployer127 := 0}
  let second : Debt := ⟨owesInterest, .educationOnly, false,
    [{period with costOfAttendance := 6000, principalApplied := 3000}], 0, 0, 200⟩
  {employee 60000 with contributions := [], debts := [first,second]}

theorem section529_principal :
    CheckWorksheetEducation.run (twoLoans false) = .ordinary 2000 ∧
    CheckWorksheetEducation.run (twoLoans true) = .ordinary 1800 ∧
    runInterest (twoLoans false) = .ordinary 1800 ∧
    runInterest (twoLoans true) = .ordinary 1800 ∧
    runInterest (joint 185000) = .ordinary 1250 := by decide +kernel

theorem unknown_principal_status :
    let d := {account with legallyOwesInterest := false, origins := []}
    let b := {joint 170000 with debts := [account,d]}
    runInterest b = loanReview ∧
    runInterest {b with claimedByAnother := true} = .special 0 ∧
    runInterest {b with debts := [account,{d with excluded529RepaymentEarnings := 0}]} =
      .ordinary 2500 := by decide +kernel

theorem half_dollar_boundaries :
    let single w := {employee w with contributions := []}
    runInterest (single 85002) = .ordinary 2500 ∧
    runInterest (single 85003) = .ordinary 2500 ∧
    A.studentLoanCore 2500 85000 15000 85003 = 2499 ∧
    runInterest (single 85004) = .ordinary 2499 ∧
    runInterest (joint 170006) = .ordinary 2500 ∧
    runInterest (joint 199994) = .ordinary 1 ∧
    runInterest (joint 200000) = .ordinary 0 ∧
    runInterest (twoLoans false) = .ordinary 1800 := by decide +kernel

theorem preserve_fractional_cents :
    let q := {employee 99997 with contributions := []}
    let small := {account with paidInterestIncludingPaymentsOnBehalf := 2799}
    -- Retained amounts of $0.4998 and $0.5000 straddle the dollar cutoff.
    runInterest {q with debts := [small]} = .ordinary 0 ∧
    runInterest q = .ordinary 1 := by decide +kernel

end TaxLaw.IndependentLoan
