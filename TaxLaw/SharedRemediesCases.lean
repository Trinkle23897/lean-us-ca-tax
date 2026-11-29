import TaxLaw.SpecialCompromise
namespace TaxLaw.SharedRemediesCases
open Lean

inductive Task where
  | recklessFees (facts : SharedRemedies.Injury)
  | utilityLien (facts : SharedRemedies.Erroneous)
  | otherSettlement (facts : SharedRemedies.Petition)
  | exciseOIC (facts : SharedRemedies.Offer)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | recklessFees (r : SharedRemedies.Damages)
  | utilityLien (r : TraderRights.ClearLien)
  | otherSettlement (r : SharedRemedies.Settlement)
  | exciseOIC (r : SharedRemedies.Relief)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .recklessFees q => toJson q
    | .utilityLien q => toJson q
    | .otherSettlement q => toJson q
    | .exciseOIC q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .recklessFees x => return .recklessFees (← SharedRemedies.recklessCase x)
  | .utilityLien x => return .utilityLien (← SharedRemedies.removeError x)
  | .otherSettlement x => return .otherSettlement (← SharedRemedies.settle x)
  | .exciseOIC x => return .exciseOIC (← SharedRemedies.compromise x)
end TaxLaw.SharedRemediesCases
