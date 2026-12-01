import TaxLaw.CheckCorporateFacts

namespace TaxLaw.CheckCorporate
open StatutoryCheck Lean

/-- Carry an independent article-specific predicate and its proof of
    unique determination over to the 2025 outcome and JSON interface. -/
theorem record_finding {X E : Type} {op : X → Option E} {test : X → E → Prop}
    (gap : String) (proof : ∀ x v, op x = some v ↔ test x v)
    (x : X) (y : Outcome E) :
    finding gap (op x) = y ↔ Finding gap (test x) y :=
  found (proof x) y

def established {X E : Type} [Repr X] [ToJson X] [FromJson X]
    [Repr E] [ToJson E] [DecidableEq E] (gap : String)
    {op : X → Option E} {test : X → E → Prop}
    (proof : ∀ x v, op x = some v ↔ test x v) (sample : X) : Rule :=
  rule (fun x => Finding gap (test x)) (fun x => finding gap (op x))
    (record_finding gap proof) sample

end TaxLaw.CheckCorporate
