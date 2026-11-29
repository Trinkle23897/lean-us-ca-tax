import TaxLaw.PteFamilies
namespace TaxLaw.PteLedger
open Lean
open Quoted
open AccountingYear (Interval)
open California (Date)
open PassThrough

def start (newer : Bool) := if newer then 2026 else 2021
def active (newer : Bool) (year : Nat) (extended : Bool) (repeal : Option Date) :=
  StateOwner.eligibleYear newer ⟨year,extended,repeal.map Date.year⟩
def baseRepeal (newer : Bool) : Date := ⟨StateOwner.lastYear newer+1,12,1⟩
def partRepeal (newer : Bool) (federalRepeal : Option Date) : Date :=
  match federalRepeal with
  | none => baseRepeal newer
  | some d => if d.stamp < (baseRepeal newer).stamp then ⟨d.year+1,12,1⟩ else baseRepeal newer
def creditRepeal (newer : Bool) : Date := ⟨StateOwner.lastYear newer+2,12,1⟩

-- A repeal in year N only stops new entity elections starting
-- January 1 after year N. A repeal or override must be verified.
theorem may_elect_in_year (newer : Bool) (year : Nat) (ext : Bool) (repeal : Option Date) :
    active newer year ext repeal ↔ start newer ≤ year ∧ year ≤ StateOwner.lastYear newer ∧
      (newer → ext) ∧ (∀ d, repeal = some d → year ≤ d.year) := by
  cases newer <;> cases repeal <;> simp [active,StateOwner.eligibleYear,start] <;> grind

theorem earlier_event (newer : Bool) (repeal : Date) (h : repeal.stamp < (baseRepeal newer).stamp) :
    partRepeal newer (some repeal) = ⟨repeal.year+1,12,1⟩ ∧
    (∀ y ext, repeal.year < y → ¬active newer y ext (some repeal)) := by
  simp only [partRepeal,h,↓reduceIte,true_and,may_elect_in_year]
  grind

def june (y : Nat) : Date := ⟨y,6,15⟩
def during (p : Interval) (d : Date) := p.first.stamp ≤ d.stamp && d.stamp ≤ p.last.stamp
def includesJune (p : Interval) := during p (june p.first.year) || during p (june p.last.year)
def firstDue (p : Interval) := p.first.year ≥ 2022 && includesJune p

theorem nominal_day (p : Interval) (single : p.last.year ≤ p.first.year+1)
    (inOrder : p.first.year ≤ p.last.year) :
    firstDue p ↔ p.first.year ≥ 2022 ∧ ∃ y, p.first.year ≤ y ∧ y ≤ p.last.year ∧ during p (june y) := by
  simp only [firstDue,includesJune,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,t|t⟩
    · exact ⟨h,_,Nat.le_refl _,inOrder,t⟩
    · exact ⟨h,_,inOrder,Nat.le_refl _,t⟩
  · rintro ⟨h,y,lo,hi,t⟩
    have : y = p.first.year ∨ y = p.last.year := by omega
    grind

theorem short_exception (p : Interval) (e : EntityElection) (newer : Bool)
    (excepted : p.first.year = 2021 ∨ includesJune p = false) :
    let a := StateOwner.outcome newer (firstDue p) e
    a.firstCents = 0 ∧ a.unpaidFirstCents = 0 ∧
    (a.bindingElection ↔ entityEligible e ∧ e.timelyOriginalElection) := by
  have h : firstDue p = false := by rcases excepted with g|g <;> simp [firstDue,g]
  simp [StateOwner.outcome,StateOwner.requiredCents,StateOwner.shortCents,StateOwner.allowed,h]

-- June presence is determined before any weekend or disaster adjustment.
theorem june_boundary :
    firstDue ⟨⟨2025,6,15⟩,⟨2025,12,31⟩⟩ ∧
    ¬firstDue ⟨⟨2025,6,16⟩,⟨2025,12,31⟩⟩ ∧
    firstDue ⟨⟨2025,7,1⟩,⟨2026,6,30⟩⟩ := by decide +kernel
end TaxLaw.PteLedger
