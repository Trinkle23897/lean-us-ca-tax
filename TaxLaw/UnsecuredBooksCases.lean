import TaxLaw.AssessmentJudgment
namespace TaxLaw.UnsecuredBooksCases
open Lean

inductive Task where
  | machinesDue (facts : UnsecuredBooks.Current)
  | releaseBond (facts : UnsecuredBooks.Objection)
  | judgedLien (facts : UnsecuredBooks.Judgment)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | machinesDue (r : UnsecuredBooks.Charges)
  | releaseBond (r : UnsecuredBooks.Security)
  | judgedLien (r : UnsecuredBooks.LienView)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .machinesDue q => toJson q
    | .releaseBond q => toJson q
    | .judgedLien q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .machinesDue x => return .machinesDue (← UnsecuredBooks.unsecured x)
  | .releaseBond x => return .releaseBond (UnsecuredBooks.protection x)
  | .judgedLien x => return .judgedLien (← UnsecuredBooks.recordedJudgment x)
end TaxLaw.UnsecuredBooksCases
