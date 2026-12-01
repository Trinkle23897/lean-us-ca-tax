import TaxLaw.StatutoryCheck

namespace TaxLaw.StatutoryCheck

/-- Compose an existing independent characterization of the values of
    a partial operation. Its caller specifies the consequence of absence. -/
def liftAnswer (ans : Option A) (report : A → Outcome E) (missing : Outcome E) :=
  match ans with
  | some a => report a
  | none => missing

def liftLaw (law : A → Prop) (report : A → Outcome E) (missing y : Outcome E) : Prop :=
  (∃ a, law a ∧ y = report a) ∨ ((∀ a, ¬law a) ∧ y = missing)

theorem lift_agrees (ans : Option A) (law : A → Prop) (report : A → Outcome E)
    (missing y : Outcome E) (reading : ∀ a, ans = some a ↔ law a) :
    liftAnswer ans report missing = y ↔ liftLaw law report missing y := by
  simp only [liftLaw, ← reading]
  cases ans <;> simp [liftAnswer, eq_comm]

def inYear (year : Nat) (answer : Outcome E) : Outcome E :=
  if year = 2025 then answer else .needs "Use the 2025 taxable year."

def thisYear (year : Nat) (law : Outcome E → Prop) (y : Outcome E) : Prop :=
  (year = 2025 ∧ law y) ∨ (year ≠ 2025 ∧ y = .needs "Use the 2025 taxable year.")

theorem year_agrees (year : Nat) (answer : Outcome E) (law : Outcome E → Prop)
    (y : Outcome E) (reading : answer = y ↔ law y) :
    inYear year answer = y ↔ thisYear year law y := by
  by_cases h : year = 2025 <;> simp [inYear, thisYear, h, ← reading, eq_comm]

end TaxLaw.StatutoryCheck
