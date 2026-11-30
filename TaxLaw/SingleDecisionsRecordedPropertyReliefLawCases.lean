import TaxLaw.SingleDecisionsRecordedPropertyReliefExamples
namespace TaxLaw.SingleDecisionsRecordedPropertyReliefLawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedPropertyRelief (facts : SingleDecisionsRecordedPropertyReliefLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedPropertyRelief (r : SingleDecisionsRecordedPropertyReliefLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedPropertyRelief q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedPropertyRelief x => return .textSingleDecisionsRecordedPropertyRelief (SingleDecisionsRecordedPropertyReliefLaw.consequence x)
end TaxLaw.SingleDecisionsRecordedPropertyReliefLawCases
