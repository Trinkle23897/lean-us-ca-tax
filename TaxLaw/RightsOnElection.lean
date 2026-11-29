import TaxLaw.ElectionByPeriod
namespace TaxLaw.MembersLaw
open Lean
open PteLedger
open California (Date)

structure Events where
  year : Nat
  extended164 : Bool
  repealed164 : Option Date
  deriving Repr,ToJson,FromJson

def eventDates (n : Bool) (x : Events) :=
  if x.repealed164.any (fun d => !d.valid) then none
  else some (active n x.year x.extended164 x.repealed164,partRepeal n x.repealed164,creditRepeal n)

theorem repeal_rule (n : Bool) (x : Events) (v : Bool × Date × Date) :
    eventDates n x = some v ↔ (∀ d, x.repealed164 = some d → d.valid) ∧
    (v.1 ↔ start n ≤ x.year ∧ x.year ≤ StateOwner.lastYear n ∧ (n → x.extended164) ∧
      (∀ d, x.repealed164 = some d → x.year ≤ d.year)) ∧
    v.2.1 = partRepeal n x.repealed164 ∧ v.2.2 = ⟨StateOwner.lastYear n+2,12,1⟩ := by
  rw [←may_elect_in_year]
  rcases v with ⟨b,d,e⟩
  unfold eventDates creditRepeal
  cases x.repealed164 <;> simp <;> grind

def asRead (ptp : Bool) (x : Nat × Option Date) : Option Date :=
  if ptp then some ⟨2021,1,1⟩ else
    match x.2 with
    | none => California.Construction.specifiedDate x.1
    | some t => if t.valid then some t else none

theorem editions_used (ptp : Bool) (x : Nat × Option Date) (t : Date) :
    asRead ptp x = some t ↔
    (ptp ∧ t = ⟨2021,1,1⟩) ∨
    (¬ptp ∧ (x.2 = some t ∧ t.valid ∨
      x.2 = none ∧ California.Construction.specifiedDate x.1 = some t)) := by
  unfold asRead; cases ptp <;> cases x.2 <;> simp <;> grind

def mathAction (n : Bool) (d : Dispute) := if d.newerProvision == n then some (effect d) else none
theorem action_by_part (n : Bool) (d : Dispute) (v : Action) :
    mathAction n d = some v ↔ d.newerProvision = n ∧ v = effect d ∧
      (∀ x, v = .mayAssessNotDeficiencyNoProtestOnThisNotice x ↔
         d.establishedCausesOnly ∧ arithmetic n d.why ∧ d.stateNoticeMailed ∧
         x = d.resultingExcessTaxDollars ∧ 0 < x) := by
  by_cases h : d.newerProvision = n
  · subst n; simp only [mathAction,beq_self_eq_true,↓reduceIte,Option.some.injEq,true_and]
    exact ⟨fun e => ⟨e.symm,e ▸ remedy d⟩,fun e => e.1.symm⟩
  · simp [mathAction,h]

def governs (n : Bool) (w : Window) := w.lots.any (fun l => l.newerProvision == n)

def accountUnder (n : Bool) (w : Window) :=
  if governs n w then (forward w).toOption else none
theorem order_of_credits (n : Bool) (w : Window) (v : Statement) :
    accountUnder n w = some v ↔ (∃ c ∈ w.lots, c.newerProvision = n) ∧
    verified w.status w.ownerYear w.lots ∧ v = statement w ∧
    v.applied = min w.taxAtTurn v.eligibleAmount ∧ v.netRemaining + v.applied = w.taxAtTurn ∧
    v.applied + v.lapsed + total Lot.available v.carry = v.openingAndNew := by
  have k : governs n w ↔ ∃ c ∈ w.lots, c.newerProvision = n := by simp [governs]
  rw [← k]
  by_cases g : governs n w
  · simp only [accountUnder,g,↓reduceIte,true_and,when_ok,forward]
    split
    · rename_i s
      exact ⟨fun h => by cases h;exact ⟨s,rfl,closing w⟩,fun h => congrArg Except.ok h.2.1.symm⟩
    · rename_i s; simp [s]
  · simp [accountUnder,g]

def agency (x : Bool × Bool × Bool) := ftbRules x.1 x.2.1 x.2.2
theorem prescribe (x : Bool × Bool × Bool) (v : Bool × Bool) :
    some (agency x) = some v ↔ (v.1 ↔ x.1 ∨ x.2.1) ∧ v.2 = x.2.2 := by
  rcases v with ⟨_,_⟩; simp [agency,ftbRules]; grind

def purposeAndDates (x : Nat × Bool) := (oldAmendments x.1,olderExpansion x.2)
theorem prior_terms (x : Nat × Bool) (v : (Bool × Bool × Bool) × Bool × String) :
    some (purposeAndDates x) = some v ↔ v = (oldAmendments x.1,olderExpansion x.2) ∧
      (v.1.1 ↔ 2021 ≤ x.1 ∧ x.1 ≤ 2025) ∧
      (v.1.2.1 ↔ 2021 ≤ x.1 ∧ x.1 ≤ 2026) ∧ (v.1.2.2 ↔ x.1 = 2026) := by
  simp only [purposeAndDates,Option.some.injEq]
  exact ⟨fun e => ⟨e.symm,e ▸ old_amendment_terms x.1⟩,fun e => e.1.symm⟩
end TaxLaw.MembersLaw
