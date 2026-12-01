import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckCorporate
open StatutoryCheck

/-- The predicate on the legal effect may characterize it by balance
    equations, interval bounds or required acts. -/
def Determination {E : Type} (applicable exceptional : Prop) (effect : E → Prop)
    (conclusion : Outcome E) : Prop :=
  match conclusion with
  | .outside => ¬applicable
  | .needs _ => False
  | .ordinary value => applicable ∧ ¬exceptional ∧ effect value
  | .special value => applicable ∧ exceptional ∧ effect value

def assess {E : Type} (applies special : Bool) (value : E) : Outcome E :=
  if !applies then .outside else if special then .special value else .ordinary value

theorem determines {E : Type} {a s : Bool} {p q : Prop} {v : E} {effect : E → Prop}
    (a_iff : a ↔ p) (s_iff : s ↔ q) (result : ∀ y, v = y ↔ effect y) (y : Outcome E) :
    assess a s v = y ↔ Determination p q effect y := by
  simp only [Determination, ← a_iff, ← s_iff]
  cases a <;> cases s <;> cases y <;> simp [assess, result]

/-- Invalid or absent supporting facts return the named missing premise. -/
def requireFacts {E : Type} (ready : Bool) (missing : String) (known : Outcome E) :=
  if ready then known else .needs missing

def Supported {E : Type} (valid : Prop) (missing : String) (determined : Prop) (y : Outcome E) :=
  (valid ∧ determined) ∨ (¬valid ∧ y = .needs missing)

theorem supported {E : Type} {r : Bool} {missing : String} {p f : Prop} {v y : Outcome E}
    (readiness : r ↔ p) (agreement : v = y ↔ f) :
    requireFacts r missing v = y ↔ Supported p missing f y := by
  simp only [Supported, ← readiness, ← agreement]
  cases r <;> simp [requireFacts, eq_comm]
end TaxLaw.CheckCorporate
