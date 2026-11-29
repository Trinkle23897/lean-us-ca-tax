import TaxLaw.GroupExamples
namespace TaxLaw.GrowersCases
open Lean

inductive Task where
  | cropDPAD (facts : Growers.Exchange)
  | farmer (facts : Growers.Farm)
  | coopGroup (facts : Growers.Chain)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | cropDPAD (r : Growers.Balance)
  | farmer (r : Growers.Joint)
  | coopGroup (r : Growers.GroupResult)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .cropDPAD q => toJson q
    | .farmer q => toJson q
    | .coopGroup q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .cropDPAD x => return .cropDPAD (← Growers.distribute x)
  | .farmer x => return .farmer (← Growers.file x)
  | .coopGroup x => return .coopGroup (← Growers.calculateGroup x)
end TaxLaw.GrowersCases
