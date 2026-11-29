import TaxLaw.ListedCredits
namespace TaxLaw.ListsCases
open Lean

inductive Task where
  | enumeration (facts : Lists.Query)
  | netTrace (facts : Lists.Sheet)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | enumeration (r : Lists.Answer)
  | netTrace (r : Lists.Lines)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .enumeration q => toJson q
    | .netTrace q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .enumeration x => return .enumeration (Lists.evaluate x)
  | .netTrace x => return .netTrace (Lists.trace x)
end TaxLaw.ListsCases
