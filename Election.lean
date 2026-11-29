import California.Combined

/-! 2025. The federal default first takes the larger deduction and then
    tries the other election. Show that these really are both explicit
    choices and that adding the California result preserves their order. -/
namespace California.Election
open TaxCode.Individual

private def fixed (h : Household) (b : Bool) := form1040With {electItemize := some b} h
private def base (h : Household) := form1040With {} h
private def below (h : Household) := (base h).itemized ≤ (base h).standardDeduction

private theorem use_standard (h : Household) (low : below h) : base h = fixed h false := by
  let a := withScheduleCQbi h
  change B.itemized a (A.agi a) ≤ B.standardDeduction a at low
  have t : ¬ B.itemized a (A.agi a) > B.standardDeduction a := by omega
  dsimp [a] at low t
  unfold base fixed form1040With
  simp only [B.taxableIncome, B.taxableBeforeQbi, B.deduction, Int.max_eq_left low, t, decide_false]
  rfl

private theorem use_itemized (h : Household) (high : ¬ below h) : base h = fixed h true := by
  let a := withScheduleCQbi h
  change ¬ B.itemized a (A.agi a) ≤ B.standardDeduction a at high
  have t : B.itemized a (A.agi a) > B.standardDeduction a := by omega
  dsimp [a] at t
  unfold base fixed form1040With
  simp only [B.taxableIncome, B.taxableBeforeQbi, B.deduction,
    Int.max_eq_right (Int.le_of_lt t), t, decide_true]
  rfl

private def lower (a b : Line) := if b.net < a.net then b else a

private theorem choose (a b : Line) :
    (lower a b = a ∧ a.net ≤ b.net) ∨ (lower a b = b ∧ b.net ≤ a.net) := by
  unfold lower
  split
  · exact .inr ⟨rfl, by omega⟩
  · exact .inl ⟨rfl, by omega⟩

private theorem choices (h : Household) :
    (form1040 h = fixed h false ∧ (fixed h false).net ≤ (fixed h true).net) ∨
    (form1040 h = fixed h true ∧ (fixed h true).net ≤ (fixed h false).net) := by
  have code : form1040 h = lower (base h)
      (fixed h (decide ((base h).itemized ≤ (base h).standardDeduction))) := rfl
  rw [code]
  by_cases e : (base h).itemized ≤ (base h).standardDeduction
  · simp only [e, decide_true]
    rw [use_standard h e]
    exact choose _ _
  · simp only [e, decide_false]
    rw [use_itemized h e]
    exact Or.symm (choose _ _)

/-- Holds for fixed annual facts, paid SALT, and a fixed California election.
    It makes no claim about whether both federal elections are legally available. -/
theorem federal_choice_minimizes_combined (h : Household) (c : Facts) (ca : Option Bool) :
    (combine h c none ca).netTax =
      min (combine h c (some false) ca).netTax (combine h c (some true) ca).netTax := by
  have diff := federal_difference_preserved h c false true ca
  change (combine h c (some false) ca).netTax - (combine h c (some true) ca).netTax =
    (fixed h false).net - (fixed h true).net at diff
  have select (b : Bool) (eq : form1040 h = fixed h b) :
      combine h c none ca = combine h c (some b) ca := by
    simp only [combine, eq, fixed]
  rcases choices h with ⟨eq, le⟩ | ⟨eq, le⟩
  · rw [select false eq]
    omega
  · rw [select true eq]
    omega

end California.Election

#print axioms California.Election.federal_choice_minimizes_combined
