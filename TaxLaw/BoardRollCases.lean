import TaxLaw.BoardEscape
namespace TaxLaw.BoardRollCases
open Lean

inductive Task where
  | boardPetition (facts : BoardRoll.Petition)
  | lateStatement (facts : BoardRoll.Missing)
  | offsetAudit (facts : BoardRoll.Audit)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | boardPetition (r : BoardRoll.Finding)
  | lateStatement (r : BoardRoll.Late)
  | offsetAudit (r : BoardRoll.Correction)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .boardPetition q => toJson q
    | .lateStatement q => toJson q
    | .offsetAudit q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .boardPetition x => return .boardPetition (← BoardRoll.process x)
  | .lateStatement x => return .lateStatement (← BoardRoll.late x)
  | .offsetAudit x => return .offsetAudit (← BoardRoll.audit x)
end TaxLaw.BoardRollCases
