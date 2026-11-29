import TaxLaw.EndingDocuments
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
structure Presence where
  incorporationCA : Option Date
  qualificationCA : Option Date
  firstBusinessCA : Option Date
  ceasedBusinessCA : Option Date
  endPaper : Option Delivered
  deriving Repr,ToJson,FromJson
def firstStamp (p q : Option Nat) : Option Nat :=
  match p,q with
  | none,b => b
  | a,none => a
  | some a,some b => some (min a b)
def beginning (x : Presence) := firstStamp (x.incorporationCA.map Date.stamp)
   (firstStamp (x.qualificationCA.map Date.stamp) (x.firstBusinessCA.map Date.stamp))
def StartsOn (p : Presence) (d : Nat) :=
   p.incorporationCA.map Date.stamp = some d ∨ p.qualificationCA.map Date.stamp = some d ∨
   p.firstBusinessCA.map Date.stamp = some d
theorem first_of_three (p : Presence) (d : Nat) :
    beginning p = some d ↔ StartsOn p d ∧ ∀ q, StartsOn p q → d ≤ q := by
  unfold beginning StartsOn
  generalize p.incorporationCA.map _ = a
  generalize p.qualificationCA.map _ = b
  generalize p.firstBusinessCA.map _ = c
  cases a <;> cases b <;> cases c <;> simp [firstStamp,or_imp,forall_and] <;> grind
def effectiveStop (x : Presence) :=
   (x.endPaper.bind formalEnd).bind fun d =>
      if x.firstBusinessCA.isNone then some d.stamp
      else x.ceasedBusinessCA.map fun e => max d.stamp e.stamp
def EndPoint (x : Presence) (v : Nat) :=
    ∃ paper, x.endPaper = some paper ∧ ∃ d, EndsOn paper d ∧
      ((x.firstBusinessCA = none ∧ v = d.stamp) ∨
        (x.firstBusinessCA ≠ none ∧ ∃ c, x.ceasedBusinessCA = some c ∧
           d.stamp ≤ v ∧ c.stamp ≤ v ∧ (v = c.stamp ∨ v = d.stamp)))
theorem last_of_two (x : Presence) (v : Nat) : effectiveStop x = some v ↔ EndPoint x v := by
   simp only [EndPoint,←filing_not_delivery,effectiveStop]
   cases x.endPaper with
   | none => simp
   | some p =>
     simp only [Option.bind_some,Option.some.injEq,exists_eq_left']
     cases formalEnd p <;> cases x.firstBusinessCA <;> cases x.ceasedBusinessCA <;> simp <;> grind
-- Registration-only corporations may never have commenced actual trade.
-- Foreign operations without a registration are reserved for separate review
-- when no withdrawal document can be filed.
def coherentContacts (x : Presence) :=
   (x.incorporationCA.isSome != x.qualificationCA.isSome) &&
    [x.incorporationCA,x.qualificationCA,x.firstBusinessCA].all (fun d => d.all Date.valid) &&
    x.ceasedBusinessCA.all (fun d => d.valid && x.firstBusinessCA.any fun f => f.stamp ≤ d.stamp) &&
    x.endPaper.all (fun f => datesOrdered f &&
       (if x.incorporationCA.isSome then
           f.certificate == .certifiedDecree || f.certificate == .dissolutionAndRequiredWindingUp
        else f.certificate == .foreignWithdrawal) &&
       (formalEnd f).all fun d =>
          [x.incorporationCA,x.qualificationCA,x.firstBusinessCA].all (fun y => y.all (fun v => v.stamp ≤ d.stamp)))
abbrev Window := Nat × Option Nat
def endpoints (x : Presence) : Option Window :=
   if coherentContacts x then (beginning x).map fun d => (d,effectiveStop x) else none
def MinTerm (x : Presence) (v : Window) :=
   coherentContacts x ∧ StartsOn x v.1 ∧ (∀ q, StartsOn x q → v.1 ≤ q) ∧
     (∀ t, v.2 = some t ↔ EndPoint x t)
theorem obligation_term (x : Presence) (v : Window) : endpoints x = some v ↔ MinTerm x v := by
   simp only [MinTerm,← last_of_two]
   have same : (∀ d, v.2 = some d ↔ effectiveStop x = some d) ↔ v.2 = effectiveStop x := by
    cases v.2 <;> cases effectiveStop x <;> simp
    rename_i a b
    exact ⟨fun h => (h b).mpr rfl, by intro h; simp [h]⟩
   rw [same];obtain ⟨a,b⟩ := v
   simp [endpoints,Option.map_eq_some_iff,first_of_three];grind
end TaxLaw.EnterpriseLaw
