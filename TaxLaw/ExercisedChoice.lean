import TaxLaw.TransportUse
import TaxLaw.PrintedQuery
namespace TaxLaw.Norms
open Lean
-- Examples of facts already resolved in the stated scope.
def purchasePermission (eligibleFacts : Option Bool) : Quoted.Query :=
  ⟨.directive buyElection,some true,conveyed eligibleFacts (some false)⟩
def filedSpecial (attempted : Bool) : Quoted.Query :=
  ⟨.directive executorElection,some true,conveyed none (some false) (some attempted)⟩
def triedToRevoke : Quoted.Query :=
  ⟨.directive noRecall6094,some true,conveyed none (some true)⟩
def applyForces (x : Quoted.Query) := Quoted.evaluate x
theorem omission_outcomes :
    let q := fun x => match (applyForces x).reading with
      | .resolved (.directive d) => d.assessmentOfObservedEntry
      | _ => none
    q (filedSpecial false) = none ∧ q (filedSpecial true) = some .no ∧
    q triedToRevoke = some .no ∧ q (purchasePermission (some true)) = some .unresolved := by
  decide +kernel
end TaxLaw.Norms
