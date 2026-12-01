import TaxLaw.CheckAlternatives
import TaxLaw.SourceDeductions

namespace TaxLaw.CheckGrossIncome
open Lean StatutoryCheck

/-- Amounts include the fair market value of compensation in kind.
    A gross gain in property is measured over basis before exclusions. -/
inductive Source where
  | services | business | propertyGain | interest | rent | royalty | dividend
  | annuity | lifeOrEndowment | pension | cancelledDebt | partnership
  | decedent | estateOrTrust | otherIncome
  deriving Repr, FromJson, ToJson

inductive Exception where
  | none
  | statutory (authority : String) (dollars : Nat)
  | unresolved
  deriving Repr, FromJson, ToJson

structure Entry where
  source : Source
  incomeBeforeExclusions : Nat
  otherLaw : Exception
  deriving Repr, FromJson, ToJson

def taxable (e : Entry) : Option Nat :=
  match e.otherLaw with
  | .none => some e.incomeBeforeExclusions
  | .statutory basis n =>
    if !basis.toList.all Char.isWhitespace && n ≤ e.incomeBeforeExclusions then
      some (e.incomeBeforeExclusions - n) else none
  | .unresolved => none

def Included (e : Entry) (n : Nat) : Prop :=
  match e.otherLaw with
  | .none => n = e.incomeBeforeExclusions
  | .statutory k a => (∃ ch ∈ k.toList, ¬ch.isWhitespace) ∧ n + a = e.incomeBeforeExclusions
  | .unresolved => False

theorem income_including_unlisted (e : Entry) (n : Nat) : taxable e = some n ↔ Included e n := by
  cases h : e.otherLaw <;> simp [taxable,Included,h] <;> grind

def sum : List Entry → Option Nat
  | [] => some 0
  | e::es => do return (← taxable e) + (← sum es)

def AllSources : List Entry → Nat → Prop
  | [], n => n = 0
  | e::es, n => ∃ a b, Included e a ∧ AllSources es b ∧ n = a+b

theorem total (es : List Entry) (n) : sum es = some n ↔ AllSources es n := by
  induction es generalizing n with
  | nil => simp [sum,AllSources,eq_comm]
  | cons e es ih =>
    simp only [sum, AllSources, ← ih, ← income_including_unlisted]
    cases taxable e <;> cases sum es <;> simp [eq_comm]

structure Receipts where
  federal : List Entry
  california : List Entry
  /-- Omit these payments from both lists. Include prior payment years
      when the third-year recapture or a modification could matter. -/
  alimony : Option Alimony.Support
  joint : Bool
  deriving Repr, FromJson, ToJson

inductive Purpose where | federalGross | stateGross | stateSupport
  deriving DecidableEq

def receipts (p : Purpose) (x : Receipts) : List Entry :=
  match p with
  | .federalGross => x.federal
  | .stateGross => x.california
  | .stateSupport => []

def maintenance (p : Purpose) (x : Receipts) : Option Alimony.Effect :=
  match x.alimony with
  | none => some (Alimony.post false 0 0)
  | some facts =>
    (Alimony.calculate facts x.joint).toOption.map fun both =>
      if p = .federalGross then both.federal else both.california

structure Combined where
  gross : Nat
  includedForSupport : Nat
  deductionForSupport : Nat
  recapture : Nat
  deriving Repr, DecidableEq, ToJson

def calculate (p : Purpose) (x : Receipts) : Option Combined := do
  let n ← sum (receipts p x)
  let s ← maintenance p x
  return ⟨n + s.included,s.included,s.deducted,s.recovered⟩

def Gross (p : Purpose) (x : Receipts) (v : Combined) : Prop :=
  ∃ n s, AllSources (receipts p x) n ∧ maintenance p x = some s ∧
    v.gross = n + s.included ∧ v.includedForSupport = s.included ∧
    v.deductionForSupport = s.deducted ∧ v.recapture = s.recovered

theorem deductions_separate (p : Purpose) (x : Receipts) (y) :
    calculate p x = some y ↔ Gross p x y := by
  cases y
  simp only [calculate,Gross,← total]
  cases sum (receipts p x) <;> cases maintenance p x <;> simp; grind

def pending : Outcome Combined := .needs "Verify the statutory exception or the payment and instrument history."
def supportOnly (p : Purpose) (x : Receipts) := p == .stateSupport && x.alimony.isNone

def run (p : Purpose) (x : Receipts) : Outcome Combined :=
  if supportOnly p x then .outside
  else liftAnswer (calculate p x) .ordinary pending

def Law (p : Purpose) (x : Receipts) (y : Outcome Combined) : Prop :=
  (p = .stateSupport ∧ x.alimony = none ∧ y = .outside) ∨
  ((p ≠ .stateSupport ∨ x.alimony ≠ none) ∧ liftLaw (Gross p x) .ordinary pending y)

theorem agrees (p : Purpose) (x : Receipts) (y) : run p x = y ↔ Law p x y := by
  have governs := lift_agrees _ _ .ordinary pending y (deductions_separate p x)
  simp only [run, Law, ← governs, supportOnly]
  simp
  grind

def testYear : Receipts :=
  let es := [Entry.mk .services 60000 .none, Entry.mk .otherIncome 500 .none]
  ⟨es,es,some {(Sourced.sample true).obligation with payer := false},false⟩

def income (p : Purpose) := rule (Law p) (run p) (agrees p) testYear

theorem same_2022_instrument :
    run .federalGross testYear = .ordinary ⟨60500,0,0,0⟩ ∧
    run .stateGross testYear = .ordinary ⟨70500,10000,0,0⟩ ∧
    run .stateSupport {testYear with alimony := some (Sourced.sample true).obligation} =
      .ordinary ⟨0,0,10000,0⟩ := by decide +kernel

structure Partial where
  nonresidentForAnyPeriod : Bool
  allowablePaymentsWhileResident : Nat
  allowablePaymentsWhileAway : Nat
  stateAGIBeforeSupport : Int
  totalAGIBeforeSupport : Int
  deriving Repr, ToJson, FromJson

inductive SupportAllocation where
  | deduction (dollars : Nat)
  | reconcile (section17302 columnE : Nat)
  deriving Repr, ToJson, DecidableEq

def limit (q : Partial) (n : Nat) := Sourced.ratable n q.stateAGIBeforeSupport q.totalAGIBeforeSupport
def amounts (q : Partial) : Option (Nat × Nat) := do
  let uniform ← limit q (q.allowablePaymentsWhileResident + q.allowablePaymentsWhileAway)
  let away ← limit q q.allowablePaymentsWhileAway
  return (uniform, q.allowablePaymentsWhileResident + away)

def Amounts (q : Partial) (v : Nat × Nat) : Prop :=
  limit q (q.allowablePaymentsWhileResident + q.allowablePaymentsWhileAway) = some v.1 ∧
  ∃ a, limit q q.allowablePaymentsWhileAway = some a ∧ v.2 = a + q.allowablePaymentsWhileResident

theorem both_bases (q : Partial) (v : Nat × Nat) : amounts q = some v ↔ Amounts q v := by
  cases v
  simp [amounts,Amounts,Option.bind_eq_some_iff]
  grind

def allocation (a : Nat × Nat) : Outcome SupportAllocation :=
  if a.1 = a.2 then .ordinary (.deduction a.1) else .special (.reconcile a.1 a.2)

def denominator : Outcome SupportAllocation := .needs "Resolve the nonpositive total AGI before alimony."
def prorate (q : Partial) :=
  if q.nonresidentForAnyPeriod then liftAnswer (amounts q) allocation denominator else .outside

def Deduction (q : Partial) (v : Outcome SupportAllocation) : Prop :=
  (¬q.nonresidentForAnyPeriod ∧ v = .outside) ∨
  (q.nonresidentForAnyPeriod ∧ liftLaw (Amounts q) allocation denominator v)

theorem deduction_agrees (q : Partial) (v) : prorate q = v ↔ Deduction q v := by
  have h := lift_agrees _ _ allocation denominator v (both_bases q)
  simp only [prorate,Deduction,← h]
  grind

def allocation17302 := rule Deduction prorate deduction_agrees ⟨true,4000,6000,40000,100000⟩

end TaxLaw.CheckGrossIncome
