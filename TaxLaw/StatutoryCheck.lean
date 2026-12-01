import Lean.Data.Json

namespace TaxLaw.StatutoryCheck
open Lean

/-- An ordinary or exceptional determination carries a typed legal effect.
    Missing an element of the determination has its own outcome. -/
inductive Outcome (E : Type) where
  | outside
  | needs (premise : String)
  | ordinary (value : E)
  | special (value : E)
  deriving Repr, DecidableEq, ToJson

/-- The relation specifies the 2025 reading. The computation takes facts
    directly. Agreement must cover the entire result for all inputs. -/
structure Rule where
  Facts : Type
  Effect : Type
  law : Facts → Outcome Effect → Prop
  run : Facts → Outcome Effect
  agrees : ∀ x y, run x = y ↔ law x y
  sample : Facts
  encode : Facts → Json
  decode : Json → Except String Facts
  encodeResult : Outcome Effect → Json
  factLiteral : Facts → String
  resultLiteral : Outcome Effect → String
  equalResults : DecidableEq (Outcome Effect)

def rule {X E : Type} [Repr X] [ToJson X] [FromJson X]
    [Repr E] [ToJson E] [DecidableEq E] (law : X → Outcome E → Prop)
    (run : X → Outcome E) (agrees : ∀ x y, run x = y ↔ law x y) (sample : X) : Rule :=
  ⟨X, E, law, run, agrees, sample, toJson, fromJson?, toJson,
   fun x => (repr x).pretty 1000000, fun y => (repr y).pretty 1000000, inferInstance⟩

end TaxLaw.StatutoryCheck
