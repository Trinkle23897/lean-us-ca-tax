import TaxLaw.CheckConformity

namespace TaxLaw.CheckSubchapterJ
open Lean StatutoryCheck

/-- The roster comes from Title 26, subtitle A, chapter 1, subchapter J.
    The repealed §682 has a separate, dated state reference. -/
inductive Query where
  | section (irc : Nat)
  | deduction642b | minimum692d2 | spouse682a
  deriving Repr, FromJson, ToJson

inductive Treatment where
  | incorporatedSubjectToModifications (date : California.Date) (chapter9Changes : List String)
  | stateExclusion (rtc : String)
  | spouseSubjectTo17737 (date : California.Date)
  deriving Repr, ToJson, DecidableEq

def changes : Nat → List String
  | 641 => ["17731.5","17742","17743","17744"]
  | 642 => ["17732","17733","17736"]
  | 645 => ["17751"]
  | 663 => ["17752"]
  | 664 => ["17755"]
  | 665 | 666 | 667 | 668 => ["17745","17779"]
  | 681 => ["17736"]
  | 685 => ["17760.5"]
  | 692 => ["17731(b)"]
  | _ => []

def run (sections : List Nat) : Query → Outcome Treatment
  | .minimum692d2 => .special (.stateExclusion "17731(b)")
  | .deduction642b => .special (.stateExclusion "17732")
  | .spouse682a => .special (.spouseSubjectTo17737 ⟨2015,1,1⟩)
  | .section n =>
    if !sections.contains n then .outside
    else if n == 646 then .special (.stateExclusion "17734.6")
    else if n == 684 then .special (.stateExclusion "17760")
    else .ordinary (.incorporatedSubjectToModifications ⟨2025,1,1⟩ (changes n))

def Law (sections : List Nat) (q : Query) (v : Outcome Treatment) : Prop :=
  match q with
  | .minimum692d2 => v = .special (.stateExclusion "17731(b)")
  | .deduction642b => v = .special (.stateExclusion "17732")
  | .spouse682a => v = .special (.spouseSubjectTo17737 ⟨2015,1,1⟩)
  | .section n =>
    (n ∉ sections ∧ v = .outside) ∨
    (n ∈ sections ∧ ((n = 646 ∧ v = .special (.stateExclusion "17734.6")) ∨
      (n = 684 ∧ v = .special (.stateExclusion "17760")) ∨
      (n ∉ [646,684] ∧ ∃ d, California.Construction.specifiedDate 2025 = some d ∧
        v = .ordinary (.incorporatedSubjectToModifications d (changes n)))))

theorem agrees (sections : List Nat) (q : Query) (v) : run sections q = v ↔ Law sections q v := by
  have h : California.Construction.specifiedDate 2025 = some ⟨2025,1,1⟩ := by decide +kernel
  cases q <;> simp [run,Law,h] <;> grind

def chapter (sections : List Nat) := rule (Law sections) (run sections) (agrees sections) .minimum692d2

end TaxLaw.CheckSubchapterJ
