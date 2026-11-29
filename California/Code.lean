import Std

namespace California.Code

structure Key where
  version : String
  number : String
  deriving BEq, DecidableEq, Hashable, Repr

structure Heading where
  path : String
  title : String
  history : String

inductive Block where
  | paragraph (text : String)
  | table (rows : List (List String))

def Block.text : Block → String
  | .paragraph s => s
  | .table rows => String.intercalate "\n" (rows.map (String.intercalate " | "))

inductive Scope where
  | thisCode | formerRTC | formerBare | federal | external | candidate | unqualified
  deriving Repr, BEq, DecidableEq

structure Reference where
  block : Nat
  number : String
  scope : Scope
  deriving DecidableEq

structure Adoption where
  target : String
  applies : Bool
  deriving DecidableEq

structure Version where
  key : Key
  heading : String
  effectiveField : Option String
  history : String
  body : List Block
  references : List Reference
  adoption : Option Adoption

/-- The two lists come from LAW_SECTION_TBL and LAW_TOC_SECTIONS_TBL, respectively. -/
structure Page where
  records : List Version
  toc : List Key
  aligned : records.map Version.key = toc

def sections (pages : List Page) := pages.flatMap Page.records
def contents (pages : List Page) := pages.flatMap Page.toc

theorem matching_keys (pages : List Page) :
    (sections pages).map Version.key = contents pages := by
  unfold sections contents
  induction pages with
  | nil => rfl
  | cons p ps ih => simp only [List.flatMap_cons, List.map_append, p.aligned, ih]

/-- A lookup never arbitrarily takes the first of several versions. -/
def unique? : List α → Option α
  | [v] => some v
  | _ => none

theorem unique_iff (vs : List α) (v : α) :
    unique? vs = some v ↔ vs = [v] := by
  cases vs with
  | nil => simp [unique?]
  | cons a as => cases as <;> simp [unique?]

def candidates (pages : List Page) (n : String) :=
  (sections pages).filter fun v => v.key.number == n

def locate (pages : List Page) (a : Nat × Nat) : Option Version := do
  let p ← pages[a.1]?
  p.records[a.2]?

def targets (missing : List String) (p : Page) : List String :=
  p.records.flatMap fun v => v.references.filterMap fun r => match r.scope with
    | .thisCode => if missing.contains r.number then none else some r.number
    | .candidate => some r.number
    | _ => none

/-- A witness proves only the existence of a number, including where
    the cited code is unclear. Missing numbers are absent on every page. -/
structure Resolved (catalog : List Page) (missing : List String) (p : Page) : Prop where
  present : ∃ locs : List (Nat × Nat), (targets missing p).map some =
    locs.map (fun a => (locate catalog a).map (fun v => v.key.number))
  absent : p.toc.all (fun k => !missing.contains k.number) = true

inductive Linked (catalog : List Page) (missing : List String) : List Page → Prop
  | nil : Linked catalog missing []
  | cons {p ps} : Resolved catalog missing p → Linked catalog missing ps → Linked catalog missing (p :: ps)

theorem linked_page {catalog pages : List Page} {missing : List String}
    (checked : Linked catalog missing pages) : ∀ p ∈ pages, Resolved catalog missing p := by
  induction checked with
  | nil => simp
  | cons h _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | tail
    · exact h
    · exact ih p tail

theorem no_version {pages : List Page} {missing : List String} (cert : Linked pages missing pages)
    {n : String} (hn : n ∈ missing) : candidates pages n = [] := by
  unfold candidates
  apply List.filter_eq_nil_iff.mpr
  intro v hv
  obtain ⟨p, hp, hv⟩ := List.mem_flatMap.mp hv
  have key : v.key ∈ p.toc := p.aligned ▸ List.mem_map_of_mem hv (f := Version.key)
  have neg := List.all_eq_true.mp (linked_page cert p hp).absent _ key
  simp at neg
  simp
  intro hit
  exact neg (hit.symm ▸ hn)

/-- Identifies one exact source version, block and reference as well as
    proving absence of that number from this catalog. No judgment of intent. -/
def MissingTarget (pages : List Page) (source : Nat × Nat) (version : String)
    (ordinal block : Nat) (n : String) : Prop :=
  (locate pages source).map (fun v => (v.key.version, v.references[ordinal]?)) =
    some (version, some ⟨block, n, .thisCode⟩) ∧
  (∃ l r : String, (locate pages source).bind (fun v => (v.body[block]?).map Block.text) =
    some (l ++ n ++ r)) ∧ candidates pages n = []

/-- A reading of a single version imposing a direct IRC adoption or exclusion.
    No inference about operative dates, the incorporated federal vintage,
    other sections or provisions not addressed by this version. -/
def ircDecision (v : Version) (applicable : Bool) (irc : String) : Option Bool :=
  match v.adoption with
  | some r => if applicable && r.target == irc then some r.applies else none
  | none => none

theorem irc_decision_iff (v : Version) (applicable b : Bool) (irc : String) :
    ircDecision v applicable irc = some b ↔
    applicable = true ∧ v.adoption = some ⟨irc, b⟩ := by
  unfold ircDecision
  cases v.adoption with
  | none => simp
  | some r => cases r; simp [and_assoc]

end California.Code
