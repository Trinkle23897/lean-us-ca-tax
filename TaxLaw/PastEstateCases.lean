import TaxLaw.OldCaseReview
namespace TaxLaw.PastEstateCases
open Lean

inductive Task where
  | statePickup (facts : Legacy.Assessment)
  | oldRemedies (facts : Legacy.AuditClaim)
  | electPanel (facts : Legacy.Dispute)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | statePickup (r : Legacy.BillOld)
  | oldRemedies (r : Legacy.Remedies)
  | electPanel (r : Legacy.ArbitrationResult)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .statePickup q => toJson q
    | .oldRemedies q => toJson q
    | .electPanel q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .statePickup x => return .statePickup (← Legacy.pickupReview x)
  | .oldRemedies x => return .oldRemedies (← Legacy.available x)
  | .electPanel x => return .electPanel (← Legacy.trackDispute x)
end TaxLaw.PastEstateCases
