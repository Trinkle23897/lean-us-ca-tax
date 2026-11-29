import TaxLaw.OpenAndClosedDefinitions
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Place)
inductive Geographic where
 | namedStates | usGeographical | foreign
 deriving DecidableEq,Repr,ToJson,FromJson
def embraces (k : Geographic) (p : Place) : Option Bool :=
 match k with
 | .namedStates | .usGeographical => provenIf (Conform.geographical p)
 | .foreign => some (!Conform.geographical p)
theorem possessions_as_states (k : Geographic) (p : Place) (v : Bool) :
 embraces k p=some v ↔
  (k=.foreign ∧ (v=true ↔ p=.foreign)) ∨
  (k≠.foreign ∧ p∈[.state,.dc,.possession] ∧ v=true) := by
  cases k <;> cases p <;> cases v <;> decide

def publicOffice (performsFunctions : Bool) := provenIf performsFunctions
theorem sufficient_trade (x v : Bool) :
    publicOffice x=some v ↔ x=true ∧ v=true := positive_only ..

structure Named1954 where
  part : Nat
  statuteYear : Nat
  chapter : Nat
  amendmentIncluded : Bool
  deriving DecidableEq,Repr,ToJson
def coversDay (company : Bool) (d : California.Date) : Option Named1954 :=
 if !d.valid then none else
  let v:=Conform.code1954 company d
  some ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩
theorem different_last_days (company : Bool) (d : California.Date) (v : Named1954) :
 coversDay company d=some v ↔ d.valid ∧ v.part=taxPart company ∧
   ((company ∧ v.statuteYear=1949 ∧ v.chapter=557 ∧ (v.amendmentIncluded=true ↔ d.stamp<19541231)) ∨
   (¬company ∧ v.statuteYear=1943 ∧ v.chapter=659 ∧ (v.amendmentIncluded=true ↔ d.stamp<19550101))) := by
   cases v;cases company <;> simp [coversDay,taxPart,Conform.code1954] <;> grind
end TaxLaw.ConstructionLaw
