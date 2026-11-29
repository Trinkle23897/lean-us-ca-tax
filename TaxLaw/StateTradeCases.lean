import TaxLaw.EquipmentRecovery
namespace TaxLaw.StateTradeCases
open Lean

inductive Task where
  | calLiter (facts : StateTrade.Volume)
  | brewDisclosure (facts : StateTrade.Field)
  | rentalRecovery (facts : StateTrade.Rental)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | calLiter (r : StateTrade.Report)
  | brewDisclosure (r : StateTrade.Disclosure)
  | rentalRecovery (r : StateTrade.Estimate)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .calLiter q => toJson q
    | .brewDisclosure q => toJson q
    | .rentalRecovery q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .calLiter x => return .calLiter (← StateTrade.useLiters x)
  | .brewDisclosure x => return .brewDisclosure (StateTrade.decision x)
  | .rentalRecovery x => return .rentalRecovery (← StateTrade.readContract x)
end TaxLaw.StateTradeCases
