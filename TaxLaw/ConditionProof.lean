import TaxLaw.Evidence
namespace TaxLaw.Conditional
open Lean
/-- Local implications between two legal propositions. "Unless" gives
    no converse. A consequence phrased negatively is kept negative.
    "May" in the consequence refers to the authority, not its exercise. -/
inductive Link where
  | sufficient | necessary | equivalent | unlessCondition
  deriving Repr, ToJson, FromJson, DecidableEq

def constrained (k : Link) (condition consequence : Bool) : Prop :=
  match k with
  | .sufficient => condition → consequence
  | .necessary => consequence → condition
  | .equivalent => condition ↔ consequence
  | .unlessCondition => condition = false → consequence

inductive Question where
  | aboutConsequence | aboutCondition
  deriving Repr, DecidableEq, FromJson, ToJson

-- The other proposition is given, by evidence independent of this
-- inference. "Not determined" means there is a countermodel in BOTH
-- directions. It never asserts that a different legal ground fails.
inductive Finding where
  | follows | ruledOut | notDetermined
  deriving Repr, DecidableEq, ToJson

def infer : Link → Question → Bool → Finding
  | .equivalent,_,v => if v then .follows else .ruledOut
  | .sufficient,.aboutConsequence,true | .necessary,.aboutCondition,true
  | .unlessCondition,_,false => .follows
  | .sufficient,.aboutCondition,false | .necessary,.aboutConsequence,false => .ruledOut
  | _,_,_ => .notDetermined

def Possible (k : Link) (ask : Question) (known requested : Bool) :=
  match ask with
  | .aboutConsequence => constrained k known requested
  | .aboutCondition => constrained k requested known

def Entails (k : Link) (ask : Question) (known : Bool) : Finding → Prop
  | .follows => Possible k ask known true ∧ ¬Possible k ask known false
  | .ruledOut => Possible k ask known false ∧ ¬Possible k ask known true
  | .notDetermined => Possible k ask known true ∧ Possible k ask known false

theorem countermodels (k : Link) (q : Question) (p : Bool) (y : Finding) :
    infer k q p = y ↔ Entails k q p y := by
  cases k <;> cases q <;> cases p <;> cases y <;>
    simp [infer,Entails,Possible,constrained]

theorem not_a_converse :
    infer .necessary .aboutConsequence true = .notDetermined ∧
    infer .sufficient .aboutConsequence false = .notDetermined ∧
    infer .unlessCondition .aboutConsequence true = .notDetermined ∧
    infer .necessary .aboutCondition true = .follows := by decide

-- Independent rules may supply additional grounds. A contradiction is
-- distinct from no evidence. The below operation intersects constraints.
def admits : Finding → Bool → Bool
  | .follows,v => v
  | .ruledOut,v => !v
  | .notDetermined,_ => true

theorem possible_values (k : Link) (q : Question) (x y : Bool) :
    admits (infer k q x) y ↔ Possible k q x y := by
  have h := (countermodels k q x _).mp rfl
  cases e : infer k q x <;> cases y <;> simp [e,admits,Entails] at * <;> grind

inductive Intersect where
  | consistent (result : Finding) | incompatible
  deriving Repr, DecidableEq, ToJson

def resolve (proofs : List Finding) :=
  match proofs.all (admits · true),proofs.all (admits · false) with
  | true,false => Intersect.consistent .follows
  | false,true => .consistent .ruledOut
  | true,true => .consistent .notDetermined
  | false,false => .incompatible

theorem conflict_iff (proofs : List Finding) :
    resolve proofs = .incompatible ↔ .follows ∈ proofs ∧ .ruledOut ∈ proofs := by
  have yes (v : Finding) : admits v true = false ↔ v = .ruledOut := by cases v <;> decide
  have no (v : Finding) : admits v false = false ↔ v = .follows := by cases v <;> decide
  unfold resolve
  have tr : proofs.all (admits · true) = false ↔ .ruledOut ∈ proofs := by simp [yes]
  have fl : proofs.all (admits · false) = false ↔ .follows ∈ proofs := by simp [no]
  grind
end TaxLaw.Conditional
