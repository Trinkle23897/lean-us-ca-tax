import TaxLaw.FuelAdvances
namespace TaxLaw.ElectronicExciseCases
open Lean

inductive Task where
  | energyBank (facts : ElectronicExcise.Payment)
  | motorDue (facts : ElectronicExcise.Advance)
  | otherRuling (facts : ElectronicExcise.Reliance)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | energyBank (r : ElectronicExcise.Result)
  | motorDue (r : ElectronicExcise.Prepaid)
  | otherRuling (r : ElectronicExcise.Alternatives)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .energyBank q => toJson q
    | .motorDue q => toJson q
    | .otherRuling q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .energyBank x => return .energyBank (← ElectronicExcise.electronicBill x)
  | .motorDue x => return .motorDue (← ElectronicExcise.advance x)
  | .otherRuling x => return .otherRuling (← ElectronicExcise.alternatives x)
end TaxLaw.ElectronicExciseCases
