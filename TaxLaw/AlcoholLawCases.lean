import TaxLaw.ExciseSanctions
namespace TaxLaw.AlcoholLawCases
open Lean

inductive Task where
  | bondTreatment (facts : AlcoholLaw.Withdrawal)
  | cellarAmount (facts : AlcoholLaw.ReserveRequest)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | bondTreatment (r : AlcoholLaw.Duties)
  | cellarAmount (r : AlcoholLaw.ReserveAmount)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .bondTreatment q => toJson q
    | .cellarAmount q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .bondTreatment x => return .bondTreatment (← AlcoholLaw.duties x)
  | .cellarAmount x => return .cellarAmount (← AlcoholLaw.reserve x)
end TaxLaw.AlcoholLawCases
