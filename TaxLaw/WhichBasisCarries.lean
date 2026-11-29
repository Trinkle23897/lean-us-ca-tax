import TaxLaw.PartBasis
namespace TaxLaw.DefinitionLaw
open Lean
open Conform (System BasisFacts)
deriving instance Repr,ToJson,FromJson for System

inductive Origin where
 | substituted | transferred | exchanged
 deriving Repr,ToJson,FromJson,DecidableEq
structure Basis where
  underCurrentOrCorrespondingPrior : System
  refersInPartToEarlierHolder : Bool
  refersInPartToOtherPropertyHeldAtAnyTimeByOwner : Bool
  deriving Repr,ToJson,FromJson
def factsAt (x : Basis) : BasisFacts :=
  ⟨x.underCurrentOrCorrespondingPrior,x.refersInPartToEarlierHolder,
    x.refersInPartToOtherPropertyHeldAtAnyTimeByOwner,false,false⟩
def incidence (j : System) (meaning : Origin) (x : Basis) :=
  match meaning with
  | .substituted => Conform.substitutedBasis j (factsAt x)
  | .transferred => Conform.transferredBasis j (factsAt x)
  | .exchanged => Conform.exchangedBasis j (factsAt x)
theorem definition_of_basis (j : System) (m : Origin) (x : Basis) (v : Bool) :
 some (incidence j m x)=some v ↔
   (v=true ↔ x.underCurrentOrCorrespondingPrior=j ∧
    ((x.refersInPartToEarlierHolder ∧ m≠.exchanged) ∨
     (x.refersInPartToOtherPropertyHeldAtAnyTimeByOwner ∧ m≠.transferred))) := by
  rw [Option.some.injEq,Bool.eq_iff_iff]
  cases m <;> simp [incidence,Conform.transferredBasis,Conform.exchangedBasis,
           Conform.substitutions,factsAt] <;> grind
theorem consequential_or (j : System) (x : Basis) :
  incidence j .substituted x = (incidence j .transferred x || incidence j .exchanged x) := rfl

/-- The gain can be deferred under one current part even where
    recognition is required in another. No prerequisite that the
    disposition produce exchange or transferred basis. -/
structure Disposed where
  propertyDisposedOf : Bool
  recognitionDeniedEvenForPart : List System
  deriving Repr,ToJson,FromJson
def transaction (j : System) (x : Disposed) :=
 Conform.nonrecognition j ⟨j,false,false,x.propertyDisposedOf,decide (j ∈ x.recognitionDeniedEvenForPart)⟩
theorem gain_or_loss_in_part (j : System) (x : Disposed) (v : Bool) :
 some (transaction j x)=some v ↔
  (v=true ↔ x.propertyDisposedOf ∧ j∈x.recognitionDeniedEvenForPart) := by
  rw [Option.some.injEq,Bool.eq_iff_iff]
  simp [transaction,Conform.nonrecognition,iff_comm]

/-- A floor on FMV when determining actual or deemed gain or loss.
    The result alone does not value an exchange or determine proceeds. -/
structure PropertyValue where
 determiningActualOrDeemedGainOrLoss : Bool
 market : Nat
 aggregateNonrecourseIndebtednessOnProperty : Nat
 deriving Repr,ToJson,FromJson
def forRecognition (q : PropertyValue) : Option Nat :=
 if q.determiningActualOrDeemedGainOrLoss then
   some (Conform.nonrecourseValue q.market q.aggregateNonrecourseIndebtednessOnProperty)
 else none
theorem value_bound (p : PropertyValue) (v : Nat) :
 forRecognition p=some v ↔ p.determiningActualOrDeemedGainOrLoss ∧ v≥p.market ∧
     v≥p.aggregateNonrecourseIndebtednessOnProperty ∧
     (v=p.market ∨ v=p.aggregateNonrecourseIndebtednessOnProperty) := by
  unfold forRecognition Conform.nonrecourseValue;grind
end TaxLaw.DefinitionLaw
