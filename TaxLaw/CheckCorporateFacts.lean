import TaxLaw.CheckCorporateAssessment

namespace TaxLaw.CheckCorporate
open StatutoryCheck

/-- Turn an already proved partial determination into an outcome without
    assigning a zero amount or a false classification to incomplete records. -/
def finding {E : Type} (gaps : String) : Option E → Outcome E
  | none => .needs gaps
  | some r => .ordinary r

def Finding {E : Type} (gaps : String) (evidence : E → Prop) : Outcome E → Prop
  | .ordinary r => evidence r
  | .needs reason => gaps = reason ∧ ¬ ∃ r, evidence r
  | _ => False

theorem found {E : Type} {gaps : String} {x : Option E} {evidence : E → Prop}
    (proven : ∀ v, x = some v ↔ evidence v) (y : Outcome E) :
    finding gaps x = y ↔ Finding gaps evidence y := by
  cases y <;> simp only [Finding, ← proven]
  all_goals cases x <;> simp [finding]

def exception (yes : Bool) := assess true yes yes

def Exception (condition : Prop) (result : Outcome Bool) :=
  (condition ∧ result = .special true) ∨ (¬condition ∧ result = .ordinary false)

theorem exceptions {b : Bool} {p : Prop} (holds : b ↔ p) (y : Outcome Bool) :
    exception b = y ↔ Exception p y := by
  rw [Exception, ← holds]
  cases b <;> simp [assess, exception, eq_comm]

end TaxLaw.CheckCorporate
