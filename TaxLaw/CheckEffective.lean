import TaxLaw.StatutoryCheck
import TaxLaw.IncomeProcedurePeriod

namespace TaxLaw.CheckEffective
open StatutoryCheck Lean California

inductive Part where
  | personalIncome | procedure | corporation | other
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Change where
  | imposition | computation | additionsOnly | penalties | creditAllowance | other
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Clock where
  | taxableYearBeginning | event
  deriving Repr, DecidableEq, FromJson, ToJson

structure Window where
  clock : Clock
  first : Date
  before : Option Date
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Override where
  | absent | express (window : Window) | differentTest
  deriving Repr, DecidableEq, FromJson, ToJson

structure ChangeFacts where
  partAffected : Part
  change : Change
  provisionChanged : Nat
  effective : Date
  yearBegins : Date
  event : Date
  actProvides : Override
  deriving Repr, FromJson, ToJson

def annual (year : Nat) : Window := ⟨.taxableYearBeginning, ⟨year,1,1⟩, none⟩
def eventWindow (d : Date) : Window := ⟨.event, d, none⟩

def choose (x : ChangeFacts) : Window :=
  if x.partAffected == .procedure && TaxableYear.laterYear x.provisionChanged then
    annual (x.effective.year + 1)
  else if x.change == .other || (x.partAffected == .corporation && x.change == .additionsOnly) then
    eventWindow x.effective
  else annual x.effective.year

def Estimated (x : ChangeFacts) : Prop :=
  x.partAffected = .procedure ∧ ((19023 ≤ x.provisionChanged ∧ x.provisionChanged ≤ 19027) ∨
    x.provisionChanged = 19136 ∨ (19142 ≤ x.provisionChanged ∧ x.provisionChanged ≤ 19151))

def Annual (x : ChangeFacts) : Prop :=
  x.change ∈ [.imposition,.computation,.penalties,.creditAllowance] ∨
    (x.change = .additionsOnly ∧ x.partAffected ≠ .corporation)

def Normal (x : ChangeFacts) (w : Window) : Prop :=
  (Estimated x ∧ w = annual (x.effective.year + 1)) ∨
  (¬Estimated x ∧ Annual x ∧ w = annual x.effective.year) ∨
  (¬Estimated x ∧ ¬Annual x ∧ w = eventWindow x.effective)

theorem clock_agrees (x : ChangeFacts) (w : Window) : choose x = w ↔ Normal x w := by
  have h : (x.partAffected == .procedure && TaxableYear.laterYear x.provisionChanged) ↔ Estimated x := by
    simp [TaxableYear.laterYear, Estimated, or_assoc]
  have g : (x.change == .other || (x.partAffected == .corporation && x.change == .additionsOnly)) ↔
      ¬Annual x := by cases p:x.change <;> simp [Annual,p]
  unfold choose Normal
  grind

structure Effect where
  period : Window
  reaches : Bool
  deriving Repr, DecidableEq, ToJson

def Window.compare (w : Window) (x : ChangeFacts) : Effect :=
  let d := if w.clock == .event then x.event else x.yearBegins
  ⟨w, w.first.stamp ≤ d.stamp && w.before.all (fun stop => d.stamp < stop.stamp)⟩

def Reaches (x : ChangeFacts) (w : Window) (a : Effect) : Prop :=
  let d := match w.clock with
    | .taxableYearBeginning => x.yearBegins
    | .event => x.event
  a.period = w ∧ (a.reaches = true ↔ w.first.stamp ≤ d.stamp ∧
    ∀ stop, w.before = some stop → d.stamp < stop.stamp)

theorem window_agrees (x : ChangeFacts) (w : Window) (a : Effect) :
    w.compare x = a ↔ Reaches x w a := by
  rcases a with ⟨period,yes⟩
  have same (k : Bool) : k = yes ↔ (yes = true ↔ k = true) := by
    cases k <;> cases yes <;> simp
  cases c:w.clock <;> cases d:w.before <;>
    simp [Window.compare,Reaches,c,d,same,show (w = period) ↔ (period = w) from eq_comm]

def usable (x : ChangeFacts) :=
  x.effective.valid && x.yearBegins.valid2025 && x.event.valid && match x.actProvides with
    | .differentTest => false
    | .express w => w.first.valid && w.before.all (fun d => d.valid && w.first.stamp < d.stamp)
    | .absent => true

def incomplete : Outcome Effect := .needs "Supply valid dates or resolve the special timing provision."

def period (p : Part) (x : ChangeFacts) : Outcome Effect :=
  if x.partAffected ≠ p then .outside
  else if !usable x then incomplete
  else match x.actProvides with
    | .absent => .ordinary ((choose x).compare x)
    | .express w => .special (w.compare x)
    | .differentTest => incomplete

def periodLaw (p : Part) (x : ChangeFacts) (v : Outcome Effect) : Prop :=
  (x.partAffected ≠ p ∧ v = .outside) ∨ (x.partAffected = p ∧
    ((¬usable x ∧ v = incomplete) ∨ (usable x ∧ ∃ w a, Reaches x w a ∧
      ((x.actProvides = .absent ∧ Normal x w ∧ v = .ordinary a) ∨
       (x.actProvides = .express w ∧ v = .special a)))))

theorem period_agrees (p : Part) (x : ChangeFacts) (v : Outcome Effect) :
    period p x = v ↔ periodLaw p x v := by
  simp only [periodLaw, ← clock_agrees, ← window_agrees]
  cases k : x.actProvides
  case differentTest => simp [period,usable,k]; grind
  all_goals simp [period,k]; grind

def timing (p : Part) : Rule :=
  let provision := match p with
    | .personalIncome => 17225
    | .corporation => 23609
    | _ => 19136
  rule (periodLaw p) (period p) (period_agrees p)
    ⟨p,.computation,provision,⟨2026,9,14⟩,⟨2025,1,1⟩,⟨2025,10,31⟩,
      if p = .procedure then .absent else .express (annual 2025)⟩

theorem notice_before_fiscal_year :
    period .procedure ⟨.procedure,.other,0,⟨2025,1,1⟩,⟨2025,7,1⟩,⟨2025,3,1⟩,.absent⟩ =
      .ordinary ⟨eventWindow ⟨2025,1,1⟩,true⟩ := by decide +kernel

end TaxLaw.CheckEffective
