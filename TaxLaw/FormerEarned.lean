import TaxLaw.CreditArticles

namespace TaxLaw.FormerEarned
open California (Date)
open FilingCredit (Worksheet result32)

-- Effective dates refer to the beginning of a taxable year. The
-- paragraph 303(i)(2) date concerns §6213, not §32(h).
def repealG (taxYearBegan : Date) : Bool := taxYearBegan.stamp > 20101231
def repealH (y : Date) (extension2010 permanent2012 : Bool) :=
  20011231 < y.stamp &&
    (y.stamp ≤ 20101231 || (y.stamp ≤ 20121231 && extension2010) ||
      (20121231 < y.stamp && permanent2012))
def section6213Change (effective : Date) : Bool := effective.stamp ≥ 20040101

theorem not_one_date :
    repealG ⟨2003,1,1⟩ = false ∧ repealH ⟨2003,1,1⟩ true true = true ∧
    section6213Change ⟨2003,1,1⟩ = false ∧
    repealH ⟨2012,1,1⟩ false true = false ∧ repealH ⟨2013,1,1⟩ true false = false := by decide +kernel

theorem enacted_windows (t : Date) :
    (repealH t true true ↔ t.stamp > 20011231) ∧
    (repealG t ↔ t.stamp > 20101231) := by
  simp [repealH,repealG]; omega

-- Last version prior to repeal, if independently found to govern.
def oldAdvance (lastTaxYearStartingThatCalendarYear : Bool) (paid3507 : List Nat) :=
  if lastTaxYearStartingThatCalendarYear then paid3507.sum else 0

def countsForOtherCredit (same32 : Bool) (added : Nat) := if same32 then added else 0

theorem no_other_credit_increase (last : Bool) (amounts : List Nat) :
    countsForOtherCredit false (oldAdvance last amounts) = 0 ∧
    oldAdvance false amounts = 0 ∧ oldAdvance true amounts = amounts.sum := ⟨rfl,rfl,rfl⟩

/-- This projection isolates two former provisions. A later year
    cannot erase a liability attributable to an earlier taxable year. -/
def overlay (began : Date) (versionsConfirmedWithoutSavings : Bool) (credit amt prepayment : Nat) :
    Option (Nat × Nat) :=
  if !began.valid || !versionsConfirmedWithoutSavings then none
  else some (if repealH began true true then credit else credit-amt,
             if repealG began then 0 else prepayment)

theorem independent_of_former_mechanisms (d : Date) (ok : d.valid) (t : d.stamp > 20101231)
    (credit amt prepayment : Nat) : overlay d true credit amt prepayment = some (credit,0) := by
  have g := (enacted_windows d).2.mpr t
  have h := (enacted_windows d).1.mpr (by omega)
  simp [overlay,ok,g,h]

theorem worksheet_2025 (x : Worksheet) (d : Date) (ok : d.valid2025) (amt prepayment room : Nat) :
    overlay d true (result32 x).toNat amt prepayment = some ((result32 x).toNat,0) ∧
    overlay d false (result32 x).toNat amt prepayment = none ∧
    result32 {x with taxRoom := room} = result32 x := by
  simp only [Date.valid2025,Bool.and_eq_true,beq_iff_eq] at ok
  have h : d.stamp > 20101231 := by unfold Date.stamp; omega
  exact ⟨independent_of_former_mechanisms d ok.2 h _ _ _,by simp [overlay],rfl⟩
end TaxLaw.FormerEarned
