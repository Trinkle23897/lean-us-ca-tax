import TaxLaw.TribalCode
namespace TaxLaw.TribalCases
open Lean

inductive Task where
  | tribalStatus (facts : Tribal.Case)
  | tribalInterest (facts : Tribal.Holding)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | tribalStatus (r : Tribal.Result)
  | tribalInterest (r : Tribal.Yield)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .tribalStatus q => toJson q
    | .tribalInterest q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .tribalStatus x => return .tribalStatus (Tribal.determine x)
  | .tribalInterest x => return .tribalInterest (← Tribal.file x)
end TaxLaw.TribalCases
