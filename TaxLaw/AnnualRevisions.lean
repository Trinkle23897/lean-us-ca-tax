import TaxLaw.TaxDeduction
namespace TaxLaw.Coupon
open Lean
/-! An adjacent annual edition is not an effective-date ruling.
  Compare complete named subsections within one federal section.
  Labels, code edition, parent section digests and text are separate. -/
structure AnnualText where
  sectionKey : String
  digest : String
  throughDate : Nat
  label : String
  heading : String
  body : String
  deriving ToJson,DecidableEq,Repr

structure Movement where
  before : AnnualText
  after : AnnualText
  key : before.sectionKey = after.sectionKey
  heading : before.heading = after.heading
  text : before.body = after.body
  changed : before.label ≠ after.label
  dates : before.throughDate = 20150105 ∧ after.throughDate = 20250106

inductive Interpretation where
  | formerTextConfirmed | currentNumberConfirmed | unresolved
  deriving Repr,FromJson,ToJson,DecidableEq

def target (q : Movement) : Interpretation → Option String
  | .formerTextConfirmed => some q.after.label
  | .currentNumberConfirmed => some q.before.label
  | .unresolved => none

theorem cannot_infer (m : Movement) (r : Interpretation) :
    m.before.body = m.after.body ∧ m.before.heading = m.after.heading ∧
      (target m r = some m.after.label ↔ r = .formerTextConfirmed) ∧
      target m .unresolved = none ∧ m.before.throughDate < m.after.throughDate := by
  have a := m.changed
  have d := m.dates
  cases r <;> simp [target,m.text,m.heading,a,d.1,d.2]

def trace (m : Movement) :=
  (m.before.sectionKey,m.before.label,m.after.label)

def selector (key old : String) (rows : List Movement) : Option Movement :=
  California.Code.unique? (rows.filter (fun m => m.before.sectionKey == key && m.before.label == old))

theorem unique_origin (key old : String) (rows : List Movement) (m : Movement)
    (chosen : selector key old rows = some m) :
    m ∈ rows ∧ m.before.sectionKey = key ∧ m.before.label = old ∧
    (∀ z ∈ rows, z.before.sectionKey = key → z.before.label = old → z = m) := by
  let sel := fun m : Movement => m.before.sectionKey == key && m.before.label == old
  have eq : rows.filter sel = [m] := by
    unfold selector California.Code.unique? at chosen
    split at chosen <;> try contradiction
    cases chosen; assumption
  have included : m ∈ rows.filter sel := by rw [eq]; simp
  simp [sel] at included
  refine ⟨included.1,included.2.1,included.2.2,?_⟩
  intro z h a b
  have inList : z ∈ rows.filter sel := by simp [sel,h,a,b]
  simpa [eq] using inList
end TaxLaw.Coupon
