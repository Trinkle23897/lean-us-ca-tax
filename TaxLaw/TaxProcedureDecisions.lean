import TaxLaw.LocalCaseProof
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
variable {X Y : Type}

/-- Each guarded procedure separates the rule's scope, a statutory override
    and their effects. An unsupported or inconsistent question stays open. -/
structure Resolution (α : Type) where
  subject : Bool
  exceptional : Bool
  elsewhere : α
  ordinarily : α
  overridden : α

namespace Resolution
def onlyWhen (a : Bool) (no yes : Y) : Resolution Y := ⟨a,false,no,yes,yes⟩

def result (t : Resolution Y) : Y :=
  if t.subject then if t.exceptional then t.overridden else t.ordinarily
  else t.elsewhere

def legalEffect (t : Resolution Y) (v : Y) : Prop :=
  (t.subject=false ∧ v=t.elsewhere) ∨
  (t.subject=true ∧ t.exceptional=false ∧ v=t.ordinarily) ∨
  (t.subject=true ∧ t.exceptional=true ∧ v=t.overridden)

theorem categories (t : Resolution Y) (v : Y) :
    result t=v ↔ legalEffect t v := by
  unfold result legalEffect
  cases t.subject <;> cases t.exceptional <;> simp [eq_comm]
end Resolution

abbrev ProcedureRule (α β : Type) := α → Option (Resolution β)

def resolve (r : ProcedureRule X Y) (x : X) := (r x).map Resolution.result

def permits (r : ProcedureRule X Y) (x : X) (v : Y) :=
  ∃ t, r x=some t ∧ t.legalEffect v

theorem prescribed_effect (r : ProcedureRule X Y) (x : X) (v : Y) :
    resolve r x=some v ↔ permits r x v := by
  simp only [resolve,permits,Option.map_eq_some_iff,Resolution.categories]

def casesFor (r : ProcedureRule X Y) : LocalCases.Branches X Y where
  subject := fun x => (r x).any Resolution.subject
  overrideRule := fun x => (r x).any Resolution.exceptional
  elsewhere := fun x => (r x).map Resolution.elsewhere
  normal := fun x => (r x).map Resolution.ordinarily
  exceptional := fun x => (r x).map Resolution.overridden

theorem resolve_by_cases (r : ProcedureRule X Y) (x : X) :
    resolve r x=(casesFor r).assigned x := by
  cases h : r x with
  | none => simp [resolve,LocalCases.Branches.assigned,casesFor,h]
  | some t => cases a : t.subject <;> cases e : t.exceptional <;>
      simp [resolve,LocalCases.Branches.assigned,casesFor,Resolution.result,h,a,e]
end TaxLaw.ReturnsAndCollectionLaw
