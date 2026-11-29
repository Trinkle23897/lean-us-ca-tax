import TaxLaw.CountyStatutes
namespace TaxLaw.CountyChargeCases
open Lean

inductive Task where
  | assessmentPaid (facts : CountyCharge.RollAndPayments)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | assessmentPaid (r : CountyCharge.Result)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .assessmentPaid q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .assessmentPaid x => return .assessmentPaid (← CountyCharge.file x)
end TaxLaw.CountyChargeCases
