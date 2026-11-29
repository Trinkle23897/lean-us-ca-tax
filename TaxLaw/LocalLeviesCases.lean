import TaxLaw.HomeTransfer
namespace TaxLaw.LocalLeviesCases
open Lean

inductive Task where
  | deedTransfer (facts : LocalLevies.Deed)
  | closingAndIncome (facts : LocalLevies.HomeClosing)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | deedTransfer (r : LocalLevies.Bill)
  | closingAndIncome (r : LocalLevies.Closed)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .deedTransfer q => toJson q
    | .closingAndIncome q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .deedTransfer x => return .deedTransfer (← LocalLevies.transfer x)
  | .closingAndIncome x => return .closingAndIncome (← LocalLevies.close x)
end TaxLaw.LocalLeviesCases
