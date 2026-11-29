import TaxLaw.PteExamples
namespace TaxLaw.PteLedger
open Lean
open Quoted
open AccountingYear (Interval)
open California (Date)
def span (plural : Bool) (lo hi : Nat) :=
  Piece.period ⟨.taxable,plural,.beginning,⟨.since,⟨lo,1,1⟩⟩,some ⟨true,none,⟨.before,⟨hi,1,1⟩⟩⟩⟩
def dates (p : Interval) := Quoted.Facts.period (.ordinary .taxable p)
def inOrder (p : Interval) := p.first.valid && p.last.valid && p.first.stamp ≤ p.last.stamp

theorem calendar_interval (p : Interval) (lo hi : Nat) (pos : 0 < lo ∧ 0 < hi)
    (plural : Bool) (ok : inOrder p) :
    interpret (span plural lo hi) (some true) (dates p) = .resolved (.condition true) ↔
      lo ≤ p.first.year ∧ p.first.year < hi := by
  have lv : (Date.mk lo 1 1).valid := by simp [Date.valid,pos.1]
  have hv : (Date.mk hi 1 1).valid := by simp [Date.valid,pos.2]
  simp only [inOrder,Bool.and_eq_true,decide_eq_true_eq] at ok
  have good := ok.1.1
  have small : 101 ≤ p.first.month*100+p.first.day ∧ p.first.month*100+p.first.day ≤ 1231 := by
    simp only [Date.valid,Bool.and_eq_true,decide_eq_true_eq] at good
    grind
  simp [interpret,Piece.valid,span,dates,decideLocal,Quoted.Window.test,Quoted.Window.tests,
        testEdge,Dates.at,comparison,Time.succeeds,lv,hv,good,ok.1.2,Nat.not_lt.mpr ok.2]
  simp only [Date.stamp]
  omega
theorem annual_bars (p : Interval) (ok : inOrder p) (ext : Bool) (r : Option Date) :
    let after := ∀ a, r = some a → p.first.year ≤ a.year
    (active false p.first.year ext r ↔
      interpret (span true 2021 2026) (some true) (dates p) = .resolved (.condition true) ∧ after) ∧
    (active true p.first.year ext r ↔
      interpret (span true 2026 2031) (some true) (dates p) = .resolved (.condition true) ∧ after ∧ ext) := by
  dsimp only
  rw [calendar_interval _ _ _ (by decide) _ ok,calendar_interval _ _ _ (by decide) _ ok]
  simp only [may_elect_in_year,start,StateOwner.lastYear,Bool.false_eq_true,↓reduceIte]
  grind

theorem old_due (p : Interval) (ok : inOrder p) (ext : Bool) (r : Option Date)
    (applicable : active false p.first.year ext r) :
    (interpret (span true 2021 2022) (some true) (dates p) = .resolved (.condition true) → ¬firstDue p) ∧
    (firstDue p ↔ includesJune p ∧
      interpret (span false 2022 2026) (some true) (dates p) = .resolved (.condition true)) := by
  rw [calendar_interval _ _ _ (by decide) _ ok,calendar_interval _ _ _ (by decide) _ ok]
  simp only [may_elect_in_year,StateOwner.lastYear,Bool.false_eq_true,↓reduceIte,
    firstDue,Bool.and_eq_true,decide_eq_true_eq] at *
  grind

def terminal (n : Bool) (p owner : Interval) :=
  p.first.year == StateOwner.lastYear n && p.last.year == owner.first.year && p.last.year != p.first.year

theorem fiscal_old (p o : Interval) (a : inOrder p) (b : inOrder o)
    (aligned : o.first.year = p.last.year) (crosses : p.last.year = p.first.year+1) :
    terminal false p o ↔
       interpret (span false 2025 2026) (some true) (dates p) = .resolved (.condition true) ∧
       interpret (span false 2026 2027) (some true) (dates o) = .resolved (.condition true) := by
  rw [calendar_interval _ _ _ (by decide) _ a,calendar_interval _ _ _ (by decide) _ b]
  simp [terminal,StateOwner.lastYear,aligned,crosses]
  omega

theorem fiscal_new (p o : Interval) (a : inOrder p) (b : inOrder o)
    (aligned : o.first.year = p.last.year) (crosses : p.last.year = p.first.year+1) :
    terminal true p o ↔
       interpret (span false 2030 2031) (some true) (dates p) = .resolved (.condition true) ∧
       interpret (span false 2031 2032) (some true) (dates o) = .resolved (.condition true) := by
  rw [calendar_interval _ _ _ (by decide) _ a,calendar_interval _ _ _ (by decide) _ b]
  simp [terminal,StateOwner.lastYear,aligned,crosses]
  omega
end TaxLaw.PteLedger
