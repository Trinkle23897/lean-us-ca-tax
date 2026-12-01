import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.TaxableRemainder

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

def granted (b : Bool) (remedy : Products.Effect) : Outcome Products.Effect :=
  if b then .special remedy else .ordinary .noGrant

def ReliefUnder (criterion : Prop) (remedy : Products.Effect) (result : Outcome Products.Effect) :=
  (criterion ∧ result = .special remedy) ∨ (¬criterion ∧ result = .ordinary .noGrant)

theorem grant_iff_criteria {X : Type} {run : X → Bool} {condition : X → Prop}
    (proof : ∀ x, run x ↔ condition x) (remedy : Products.Effect) (x : X) (y : Outcome Products.Effect) :
    granted (run x) remedy = y ↔ ReliefUnder (condition x) remedy y := by
  simp only [ReliefUnder,←proof]
  cases run x <;> simp [granted,eq_comm]

def relief {X : Type} [Repr X] [ToJson X] [FromJson X] {run : X → Bool} {condition : X → Prop}
    (proof : ∀ x, run x ↔ condition x) (remedy : Products.Effect) (sample : X) :=
  rule (fun x => ReliefUnder (condition x) remedy) (fun x => granted (run x) remedy)
    (grant_iff_criteria proof remedy) sample

end TaxLaw.CheckCorporate
