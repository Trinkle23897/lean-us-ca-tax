import TaxLaw.ExercisedChoice
namespace TaxLaw.NormsCases
open Lean

inductive Task where
  | adoptionAssistance (facts : Norms.Placement)
  | estateLandSale (facts : Norms.LandInheritance)
  | replacementSold (facts : Norms.CashRound)
  | coupleIssuer (facts : Norms.Cohort)
  | taxOnFleet (facts : Norms.Fleet)
  | forceReading (facts : Quoted.Query)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | adoptionAssistance (r : Norms.Assisted)
  | estateLandSale (r : Norms.InheritedResult)
  | replacementSold (r : Norms.RoundResult)
  | coupleIssuer (r : Norms.CohortReturn)
  | taxOnFleet (r : Norms.Comparison)
  | forceReading (r : Quoted.Answer)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .adoptionAssistance q => toJson q
    | .estateLandSale q => toJson q
    | .replacementSold q => toJson q
    | .coupleIssuer q => toJson q
    | .taxOnFleet q => toJson q
    | .forceReading q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .adoptionAssistance x => return .adoptionAssistance (← Norms.assistedReturn x)
  | .estateLandSale x => return .estateLandSale (← Norms.inheritAndSell x)
  | .replacementSold x => return .replacementSold (← Norms.roundTrip x)
  | .coupleIssuer x => return .coupleIssuer (← Norms.sameCompany x)
  | .taxOnFleet x => return .taxOnFleet (← Norms.fleetTax x)
  | .forceReading x => return .forceReading (Norms.applyForces x)
end TaxLaw.NormsCases
