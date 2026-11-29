import TaxLaw.BeforeAndAfterSB711
namespace TaxLaw.SubSLawCases
open Lean

inductive Task where
  | sInTwoLayers (facts : SubSLaw.SoleS)
  | textSubS (facts : SubSLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | sInTwoLayers (r : SubSLaw.TwoFilers)
  | textSubS (r : SubSLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .sInTwoLayers q => toJson q
    | .textSubS q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .sInTwoLayers x => return .sInTwoLayers (← SubSLaw.activeS x)
  | .textSubS x => return .textSubS (SubSLaw.consequence x)
end TaxLaw.SubSLawCases
