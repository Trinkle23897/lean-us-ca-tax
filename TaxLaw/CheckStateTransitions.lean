import TaxLaw.CheckAlternatives
import TaxLaw.Exchanges
import TaxLaw.BusinessExpenses
import TaxLaw.ConstructionRules

namespace TaxLaw.CheckStateTransitions
open Lean StatutoryCheck
open California (Date)
open California.Construction (specifiedDate)

inductive Restriction where
  | residenceDebt | firstResponder | livestock

def period (r : Restriction) (d : Date) : Prop :=
  match r with
  | .residenceDebt => 20070101 ≤ d.stamp ∧ d.stamp < 20150101
  | .firstResponder => 20270101 ≤ d.stamp
  | .livestock => d.stamp < 19980101

private def gap : Outcome Unit := .needs "Check the discharge date or taxable year beginning in 2025."

def decideWindow (d : Date) : Outcome Unit := if d.valid2025 then .outside else gap
def Window (r : Restriction) (d : Date) (q : Outcome Unit) :=
  (d.valid2025 ∧ ¬period r d ∧ q = .outside) ∨ (¬d.valid2025 ∧ q = gap)

theorem date_excludes (r : Restriction) (d : Date) (y : Outcome Unit) :
    decideWindow d = y ↔ Window r d y := by
  have no : d.valid2025 → ¬period r d := by
    intro ok
    have limits : 20250101 ≤ d.stamp ∧ d.stamp ≤ 20251231 := by
      simp [Date.valid2025, Date.valid] at ok
      unfold Date.stamp
      split at ok <;> (first | omega | split at ok <;> omega)
    cases r <;> unfold period <;> omega
  cases h : d.valid2025 <;> simp [Window,decideWindow,h,eq_comm]
  exact fun _ => no h

def window (w : Restriction) := rule (Window w) decideWindow (date_excludes w) ⟨2025,12,31⟩

/-- Section 18031.5 stops using the income test in 2025. Both
    the transfer and receipt dates still matter. -/
structure Swap where
  yearBeginning : Date
  disposed : Date
  received : Date
  commonReturnHeadOrSurvivor : Bool
  startingYearAGI : Int
  deriving Repr, ToJson, FromJson

def orderly (q : Swap) :=
  q.yearBeginning.valid2025 && q.disposed.valid && q.received.valid

def facts (q : Swap) : Disposition.Transition :=
  ⟨q.yearBeginning.stamp,q.disposed.stamp,q.received.stamp,q.commonReturnHeadOrSurvivor,q.startingYearAGI⟩

private def unresolved : Outcome Bool := .needs "Check the exchange dates and tax year."

def realOnly (q : Swap) : Outcome Bool :=
  if orderly q then .ordinary (Disposition.realOnly false (facts q)) else unresolved

def Exchange (q : Swap) (y : Outcome Bool) :=
  (¬orderly q ∧ y = unresolved) ∨ (orderly q ∧ ∃ real,
    y = .ordinary real ∧ (real = true ↔ min q.disposed.stamp q.received.stamp > 20190110))

theorem both_sides (q : Swap) (y : Outcome Bool) : realOnly q = y ↔ Exchange q y := by
  by_cases ok : orderly q
  · have bound : 20250101 ≤ (facts q).taxableStart := by
      simp [orderly,Date.valid2025, Date.valid] at ok
      simp [facts,Date.stamp]
      omega
    have combined : Disposition.actualAfter (facts q) = true ↔
        min q.disposed.stamp q.received.stamp > 20190110 := by
      simp [Disposition.actualAfter,facts]
      omega
    rw [realOnly, ite_eq_left ok,(Disposition.sunset (facts q) bound).1]
    simp only [Exchange, ok, not_true_eq_false, false_and, false_or, true_and, ← combined]
    cases e : Disposition.actualAfter (facts q) <;> simp [eq_comm]
  · simp [realOnly, Exchange, ok,eq_comm]

def swap : Swap := ⟨⟨2025,1,1⟩,⟨2025,3,1⟩,⟨2025,6,5⟩,true,48000⟩
def section1031 := rule Exchange realOnly both_sides swap

theorem income_test_ends :
    Disposition.realOnly false {(facts swap) with taxableStart := 20240101} = false ∧
    realOnly swap = .ordinary true := by decide +kernel

inductive Designation where
  | internalRevenueCode | code1954 | code1986 | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Usage where
  name : Designation
  dateSpecifiedElsewhere : Option Date
  deriving Repr, ToJson, FromJson

def reference (a : Usage) : Outcome Date :=
  if a.name == .other then .outside
  else match a.dateSpecifiedElsewhere with
    | some d => if d.valid then .special d else .needs "Invalid special date."
    | none => .ordinary ⟨2025,1,1⟩

def Title26 (a : Usage) (y : Outcome Date) :=
  (a.name = .other ∧ y = .outside) ∨ (a.name ≠ .other ∧
    match a.dateSpecifiedElsewhere with
    | some d => (d.valid ∧ y = .special d) ∨ (¬d.valid ∧ y = .needs "Invalid special date.")
    | none => ∃ d, specifiedDate 2025 = some d ∧ y = .ordinary d)

theorem applicable_edition (a : Usage) (y : Outcome Date) : reference a = y ↔ Title26 a y := by
  have d : specifiedDate 2025 = some ⟨2025,1,1⟩ := by decide +kernel
  cases e : a.dateSpecifiedElsewhere <;> simp [reference,Title26,e,d] <;> grind

def code := rule Title26 reference applicable_edition ⟨.code1954,none⟩

structure Employment where
  publiclyHeld : Bool
  principalFinancialOrExecutiveOfficer : Bool
  amongThreeOtherHighestReportableOfficers : Bool
  priorCoveredIn2017OrLater : Bool
  bindingFrom : Option Date
  materiallyChangedAfterMarch2019 : Bool
  oldLawAmountSubjectToLimit : Nat
  aggregatePay : Nat
  deriving Repr, ToJson, FromJson

def employee (x : Employment) := x.principalFinancialOrExecutiveOfficer ||
  x.amongThreeOtherHighestReportableOfficers || x.priorCoveredIn2017OrLater

def contract (x : Employment) : Expense.Contract :=
  ⟨x.bindingFrom.map Date.stamp,x.materiallyChangedAfterMarch2019,employee x,
    x.oldLawAmountSubjectToLimit,x.aggregatePay⟩

def exception (x : Employment) :=
  ¬x.materiallyChangedAfterMarch2019 ∧ ∃ d, x.bindingFrom = some d ∧ d.stamp ≤ 20190331

def disallowed (x : Employment) : Outcome Nat :=
  if !x.publiclyHeld then .outside
  else if !x.bindingFrom.all Date.valid then .needs "Invalid contract date."
  else
    let n := Expense.disallowedPay true (contract x)
    if Expense.protectedContract true (contract x) then .special n else .ordinary n

def Ceiling (x : Employment) (y : Outcome Nat) :=
  (¬x.publiclyHeld ∧ y = .outside) ∨ (x.publiclyHeld ∧
    ((¬x.bindingFrom.all Date.valid ∧ y = .needs "Invalid contract date.") ∨
    (x.bindingFrom.all Date.valid ∧
      ((exception x ∧ y = .special (min x.oldLawAmountSubjectToLimit x.aggregatePay - 1000000)) ∨
       (¬exception x ∧ y = .ordinary (if employee x then x.aggregatePay - 1000000 else 0))))))

theorem shielded_contract (x : Employment) : Expense.protectedContract true (contract x) = true ↔
    exception x := by
  cases e : x.bindingFrom <;> simp [Expense.protectedContract,contract,exception,e]

theorem compensation (x : Employment) (y : Outcome Nat) : disallowed x = y ↔ Ceiling x y := by
  unfold disallowed Ceiling
  rw [← shielded_contract x]
  unfold Expense.disallowedPay
  generalize (1000000 : Nat) = cap
  rw [Nat.min_comm x.oldLawAmountSubjectToLimit]
  cases x.publiclyHeld <;> cases x.bindingFrom.all Date.valid <;>
    cases Expense.protectedContract true (contract x) <;> simp [contract] <;> try exact eq_comm
  by_cases on : employee x <;> simp [on,eq_comm]

def executive : Employment := ⟨true,true,false,false,some ⟨2019,3,31⟩,false,0,1200000⟩
def pay := rule Ceiling disallowed compensation executive

theorem april_one :
    disallowed executive = .special 0 ∧
    disallowed {executive with bindingFrom := some ⟨2019,4,1⟩} = .ordinary 200000 :=
  by decide +kernel
end TaxLaw.CheckStateTransitions
