import TaxLaw.RailReassessment
namespace TaxLaw.RailcarsCases
open Lean

inductive Task where
  | stateRailRoll (facts : Railcars.RailYear)
  | railCalendar (facts : Railcars.Calendar)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | stateRailRoll (r : Railcars.RailBill)
  | railCalendar (r : Railcars.Schedule)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .stateRailRoll q => toJson q
    | .railCalendar q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .stateRailRoll x => return .stateRailRoll (← Railcars.assess25 x)
  | .railCalendar x => return .railCalendar (Railcars.schedule x)
end TaxLaw.RailcarsCases
