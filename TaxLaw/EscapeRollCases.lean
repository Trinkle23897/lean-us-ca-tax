import TaxLaw.MapEvidence
namespace TaxLaw.EscapeRollCases
open Lean

inductive Task where
  | rollPenalty (facts : EscapeRoll.Correction)
  | rollTimeline (facts : EscapeRoll.Timetable)
  | personalPropertyReturn (facts : EscapeRoll.Statement)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | rollPenalty (r : EscapeRoll.Bill)
  | rollTimeline (r : EscapeRoll.Timeline)
  | personalPropertyReturn (r : EscapeRoll.Due)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .rollPenalty q => toJson q
    | .rollTimeline q => toJson q
    | .personalPropertyReturn q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .rollPenalty x => return .rollPenalty (← EscapeRoll.tax x)
  | .rollTimeline x => return .rollTimeline (← EscapeRoll.verify x)
  | .personalPropertyReturn x => return .personalPropertyReturn (← EscapeRoll.filed x)
end TaxLaw.EscapeRollCases
