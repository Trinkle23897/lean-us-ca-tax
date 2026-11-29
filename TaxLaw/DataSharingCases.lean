import TaxLaw.InteragencyPurpose
namespace TaxLaw.DataSharingCases
open Lean

inductive Task where
  | inspectTaxData (facts : DataSharing.Discovery)
  | healthTags (facts : DataSharing.Exchange)
  | localTaxData (facts : DataSharing.City)
  | donorChoices (facts : DataSharing.Election)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | inspectTaxData (r : DataSharing.Provisions)
  | healthTags (r : DataSharing.Scope)
  | localTaxData (r : DataSharing.Duties)
  | donorChoices (r : DataSharing.Checkbox)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .inspectTaxData q => toJson q
    | .healthTags q => toJson q
    | .localTaxData q => toJson q
    | .donorChoices q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .inspectTaxData x => return .inspectTaxData (← DataSharing.compareAccess x)
  | .healthTags x => return .healthTags (← DataSharing.coverageAccess x)
  | .localTaxData x => return .localTaxData (← DataSharing.municipal x)
  | .donorChoices x => return .donorChoices (← DataSharing.returns x)
end TaxLaw.DataSharingCases
