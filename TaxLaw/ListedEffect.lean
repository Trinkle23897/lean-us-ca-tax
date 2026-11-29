import TaxLaw.ListedAmounts
namespace TaxLaw.Lists
open Lean
open California (Date)
inductive Operator where
  | logic (kind : Relation)
  | quantity (kind : Calculation)
  | earlier | later
  deriving FromJson, ToJson, Repr, DecidableEq

def Operator.arityOk (op : Operator) (n : Nat) :=
  match op with
  | .logic _ | .quantity .sum => decide (2 ≤ n)
  | _ => n == 2

-- Position numbers are local to a version. Use the actual ordered
-- start of each printed subparagraph, even if it has several lines.
inductive Values where
  | checks (facts : List (Nat × Option Bool))
  | amounts (denominator : Nat) (facts : List (Nat × Int))
  | dates (facts : List (Nat × Date))
  deriving FromJson, ToJson, Repr, DecidableEq

def Values.positions : Values → List Nat
  | .checks xs => xs.map Prod.fst
  | .amounts _ xs => xs.map Prod.fst
  | .dates xs => xs.map Prod.fst

inductive Effect where
  | test (out : Finding) | amount (x : Fraction) | day (d : Date)
  deriving ToJson, Repr, DecidableEq

def select : Operator → Values → Option Effect
  | .logic r, .checks xs => (conclusion r (xs.map Prod.snd)).map .test
  | .quantity q, .amounts d xs => (amount q d (xs.map Prod.snd)).map .amount
  | .earlier, .dates xs => (chooseDay true (xs.map Prod.snd)).map .day
  | .later, .dates xs => (chooseDay false (xs.map Prod.snd)).map .day
  | _, _ => none

def Calendared (earlier : Bool) (parts : List Date) (r : Date) : Prop :=
  ∃ a b, parts = [a,b] ∧ a.valid ∧ b.valid ∧
    if earlier then (a.stamp ≤ b.stamp ∧ r = a) ∨ (b.stamp < a.stamp ∧ r = b)
               else (b.stamp ≤ a.stamp ∧ r = a) ∨ (a.stamp < b.stamp ∧ r = b)

theorem calendared (e : Bool) (ds : List Date) (z : Date) :
    chooseDay e ds = some z ↔ Calendared e ds z := by
  cases ds with
  | nil => simp [Calendared,chooseDay]
  | cons a rest =>
    cases rest with
    | nil => simp [Calendared,chooseDay]
    | cons b tail =>
      cases tail with
      | cons _ _ => simp [Calendared,chooseDay]
      | nil => cases e <;> simp [Calendared,chooseDay] <;> grind

inductive Entails : Operator → Values → Effect → Prop
  | test (agreed : ∀ ys, Completes (xs.map Prod.snd) ys → resolved (r == .allOf) ys = b)
      (positive : supports r b = some z) : Entails (.logic r) (.checks xs) (.test z)
  | amount (exact : Specifies q d (xs.map Prod.snd) z) :
      Entails (.quantity q) (.amounts d xs) (.amount z)
  | early (valid : Calendared true (xs.map Prod.snd) z) : Entails .earlier (.dates xs) (.day z)
  | late (valid : Calendared false (xs.map Prod.snd) z) : Entails .later (.dates xs) (.day z)

theorem selected (op : Operator) (v : Values) (z : Effect) :
    select op v = some z ↔ Entails op v z := by
  constructor
  · intro h
    cases op <;> cases v <;> simp only [select, Option.map_eq_some_iff] at h <;> try contradiction
    all_goals obtain ⟨a,h,rfl⟩ := h
    · obtain ⟨_,ok,q⟩ := (only_entailed ..).mp h
      exact .test ok q
    · exact .amount ((specified ..).mp h)
    · exact .early ((calendared ..).mp h)
    · exact .late ((calendared ..).mp h)
  · intro h
    cases h with
    | test h p => simp [select,(only_entailed ..).mpr ⟨_,h,p⟩]
    | amount h => simp [select,(specified ..).mpr h]
    | early h | late h => simp [select,(calendared ..).mpr h]

inductive Verdict where | review | outside | resolved (localEffect : Effect)
  deriving ToJson, Repr, DecidableEq

structure Evidence where
  scopeAndReading : Option Bool
  slots : Values
  deriving ToJson, FromJson, Repr

def read (op : Operator) (positions : List Nat) (e : Evidence) : Verdict :=
  match e.scopeAndReading with
  | none => .review
  | some false => .outside
  | some true =>
    if op.arityOk positions.length && e.slots.positions == positions then
      ((select op e.slots).map Verdict.resolved).getD .review
    else .review

theorem valid_inference (op : Operator) (ps : List Nat) (e : Evidence) (out : Effect) :
    read op ps e = .resolved out ↔ e.scopeAndReading = some true ∧ op.arityOk ps.length ∧
      e.slots.positions = ps ∧ Entails op e.slots out := by
  simp only [read,←selected]
  cases e.scopeAndReading with
  | none => simp
  | some b =>
    cases b
    · simp
    · cases select op e.slots <;> simp <;> grind

theorem reorder_rejected (op : Operator) (expected : List Nat) (e : Evidence)
    (applies : e.scopeAndReading = some true) (h : e.slots.positions ≠ expected) :
    read op expected e = .review := by simp [read,applies,h]
end TaxLaw.Lists
