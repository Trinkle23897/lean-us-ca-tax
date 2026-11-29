import TaxLaw.ListedLanguage
namespace TaxLaw.Lists
open Lean
abbrev Line := String × String
abbrev Parts := List (List Line)

def positions (next : Nat) : Parts → List Nat
  | [] => []
  | p::tail => next :: positions (next+p.length) tail

theorem entries (i : Nat) (ps : Parts) : (positions i ps).length = ps.length := by
  induction ps generalizing i <;> simp_all [positions]

theorem sources (ps : Parts) (i : Nat) (ok : ps.all (fun p => !p.isEmpty)) :
    (positions i ps).Pairwise (· < ·) ∧
    ∀ k ∈ positions i ps, i ≤ k ∧ k < i + ps.flatten.length := by
  induction ps generalizing i with
  | nil => simp [positions]
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have n : 0 < p.length := by cases p <;> simp_all
    obtain ⟨h,l⟩ := ih (i+p.length) ok.2
    simp only [positions,List.pairwise_cons,List.mem_cons,List.flatten_cons,List.length_append]
    constructor
    · exact ⟨by intro j mem; have := l _ mem; omega,h⟩
    · rintro j (rfl | mem)
      · omega
      · have := l _ mem
        omega

def pivot (ps : Parts) : Option String :=
  ((ps.dropLast.getLast?).bind List.getLast?).map Prod.snd

def Connected (cue : Cue) (parts : Parts) (context : String) : Prop :=
  match cue.connector with
  | none => context = ""
  | some t => pivot parts = some (context ++ t ++ "")

-- For a federal list the connector following the penultimate item
-- is part of the proof. For California the cue names the quantifier.
structure Mark where
  line : Line
  parts : Parts
  before : String
  cue : Cue
  bridgeContext : String
  op : Operator
  chosen : cue.operation = some op
  heading : line.2 = before ++ cue.heading ++ ""
  linking : Connected cue parts bridgeContext
  admissible : op.arityOk parts.length && (!cue.pairOnly || parts.length == 2)
  nonempty : parts.all (fun p => !p.isEmpty)

def Mark.block (m : Mark) := m.line :: m.parts.flatten
def Mark.indices (m : Mark) (i : Nat) := positions (i+1) m.parts
def Mark.read (m : Mark) (i : Nat) := Lists.read m.op (m.indices i)

def Bound (m : Mark) (body : List Line) (i : Nat) : Prop :=
  (body.drop i).take m.block.length = m.block

theorem fits (m : Mark) (h : Bound m body i) :
    i < i + m.block.length ∧ i + m.block.length ≤ body.length := by
  have len := congrArg List.length h
  simp only [List.length_take,List.length_drop,Mark.block,List.length_cons] at len ⊢
  omega

theorem bound_effect (m : Mark) (body : List Line) (i : Nat) (h : Bound m body i) :
    (body.drop i).take m.block.length = (m.line.1,m.before ++ m.cue.heading ++ "") :: m.parts.flatten ∧
    m.cue.operation = some m.op ∧ Connected m.cue m.parts m.bridgeContext ∧
    (m.indices i).Pairwise (· < ·) ∧ (∀ k ∈ m.indices i, i < k ∧ k < body.length) ∧
    ∀ e y, m.read i e = .resolved y ↔
      e.scopeAndReading = some true ∧ e.slots.positions = m.indices i ∧ Entails m.op e.slots y := by
  have room := (fits m h).2
  obtain ⟨ordered,inside⟩ := sources m.parts (i+1) m.nonempty
  refine ⟨by rw [←m.heading]; exact h,m.chosen,m.linking,ordered,?_,?_⟩
  · intro k mem
    have := inside _ mem
    simp only [Mark.block,List.length_cons] at room
    omega
  · intro e y
    have a := m.admissible
    simp only [Bool.and_eq_true] at a
    simp only [Mark.read,valid_inference,Mark.indices,entries,a.1,true_and]

structure Query where
  op : Operator
  expected : List Nat
  evidence : Evidence
  deriving FromJson, ToJson, Repr

def run (q : Query) : Verdict :=
  if q.expected.Pairwise (· < ·) then read q.op q.expected q.evidence else .review

theorem query_matches (m : Mark) (i : Nat) (e : Evidence) :
    run ⟨m.op,m.indices i,e⟩ = m.read i e := by
  simp only [run,Mark.read,Mark.indices,(sources m.parts (i+1) m.nonempty).1,↓reduceIte]
end TaxLaw.Lists
