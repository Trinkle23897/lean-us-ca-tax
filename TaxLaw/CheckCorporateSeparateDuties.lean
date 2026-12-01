import TaxLaw.CheckCorporateFacts

namespace TaxLaw.CheckCorporate
open StatutoryCheck

/-- A section can assign different duties to a taxpayer and a public
    agency. Preserve the entire outcome when specifying which duty. -/
def identified {A B : Type} (role : A → B) : Outcome A → Outcome B
  | .outside => .outside
  | .needs text => .needs text
  | .special v => .special (role v)
  | .ordinary v => .ordinary (role v)

def Assigned {A B : Type} (role : A → B) (terms : Outcome A → Prop) (y : Outcome B) :=
  ∃ c, terms c ∧ identified role c = y

theorem assigned {A B : Type} {terms : Outcome A → Prop} {calcValue : Outcome A}
    (h : ∀ c, calcValue = c ↔ terms c) (role : A → B) (y : Outcome B) :
    identified role calcValue = y ↔ Assigned role terms y := by
  simp [Assigned,←h]

end TaxLaw.CheckCorporate
