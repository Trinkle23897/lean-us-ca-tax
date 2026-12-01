import TaxLaw.CheckConformity

namespace TaxLaw.CheckStateReferences
open StatutoryCheck Lean CheckConformity
open CheckEffective (Part)

structure PublicClause where
  publicLaw : String
  provision : String
  deriving Repr, DecidableEq, ToJson

/-- An instruction to disregard an amendment has a smaller scope than
    an instruction to disregard the federal provision itself. -/
inductive Effect where
  | excluded
  | incorporatedThrough (date : California.Date)
  | followFederalForSamePeriod
  | omitChanges (enactments : List PublicClause)
  | useStateReferences (insteadOfIRC : String) (stateReferences : List String)
  | domesticCCorporationRequired
  deriving Repr, ToJson, DecidableEq

structure Entry where
  federal : Target
  action : Effect

def fits (e : Entry) (ref : Target) :=
  decide (e.federal.number = ref.number) &&
    decide (ref.labels.take e.federal.labels.length = e.federal.labels)

def Covers (e : Entry) (ref : Target) : Prop :=
  e.federal.number = ref.number ∧ ∃ tail, ref.labels = e.federal.labels ++ tail

theorem address_and_descendants (e : Entry) (ref : Target) :
    fits e ref = true ↔ Covers e ref := by
  simp only [fits, Covers, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,ref.labels.drop e.federal.labels.length,?_⟩
    have m := List.take_append_drop e.federal.labels.length ref.labels
    rw [k] at m
    exact m.symm
  · rintro ⟨h,tail,k⟩
    simp [h,k]

/-- More specific exceptions precede the general reference. Only the
    first applicable directive of this state section is returned. -/
def selected (rows : List Entry) (ref : Target) : Outcome Effect :=
  match rows.find? (fits · ref) with
  | none => .outside
  | some e => .ordinary e.action

def Priority (ref : Target) (answer : Outcome Effect) : List Entry → Prop
  | [] => answer = .outside
  | e :: rest => (Covers e ref ∧ answer = .ordinary e.action) ∨
      (¬Covers e ref ∧ Priority ref answer rest)

theorem precedence (xs : List Entry) (ref : Target) (v : Outcome Effect) :
    selected xs ref = v ↔ Priority ref v xs := by
  induction xs with
  | nil => simp [Priority,selected,eq_comm]
  | cons e rest ih =>
    simp only [Priority, ← address_and_descendants, ← ih]
    cases h : fits e ref <;> simp [selected,h,eq_comm]

def interpret (part : Part) (rows : List Entry) (q : ReferenceQuery) :=
  if q.regime = part then selected rows q.reference else .outside

def Statute (part : Part) (rows : List Entry) (q : ReferenceQuery) (v : Outcome Effect) :=
  (q.regime ≠ part ∧ v = .outside) ∨ (q.regime = part ∧ Priority q.reference v rows)

theorem incorporates (part : Part) (rows : List Entry) (q : ReferenceQuery) (v : Outcome Effect) :
    interpret part rows q = v ↔ Statute part rows q v := by
  by_cases h : q.regime = part <;> simp [interpret,Statute,h,← precedence,eq_comm]

def provisions (part : Part) (first : Entry) (rest : List Entry) :=
  rule (Statute part (first::rest)) (interpret part (first::rest))
    (incorporates part (first::rest)) ⟨part,first.federal⟩

def baseYear := Effect.incorporatedThrough ⟨2025,1,1⟩
def formerYear := Effect.incorporatedThrough ⟨2015,1,1⟩

def accounting : List Entry :=
  [⟨⟨"481",["d"]⟩,.excluded⟩, ⟨⟨"481",[]⟩,baseYear⟩]

theorem conversion_exception :
    interpret .corporation accounting ⟨.corporation,⟨"481",["d","1"]⟩⟩ = .ordinary .excluded ∧
    interpret .corporation accounting ⟨.corporation,⟨"481",["a","1"]⟩⟩ = .ordinary baseYear ∧
    interpret .corporation accounting ⟨.personalIncome,⟨"481",["d"]⟩⟩ = .outside :=
  by decide +kernel

end TaxLaw.CheckStateReferences
