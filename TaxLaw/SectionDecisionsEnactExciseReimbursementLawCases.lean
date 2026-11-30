import TaxLaw.SectionDecisionsEnactExciseReimbursementExamples
namespace TaxLaw.SectionDecisionsEnactExciseReimbursementLawCases
open Lean

inductive Task where
  | textSectionDecisionsEnactExciseReimbursement (facts : SectionDecisionsEnactExciseReimbursementLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisionsEnactExciseReimbursement (r : SectionDecisionsEnactExciseReimbursementLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisionsEnactExciseReimbursement q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisionsEnactExciseReimbursement x => return .textSectionDecisionsEnactExciseReimbursement (SectionDecisionsEnactExciseReimbursementLaw.consequence x)
end TaxLaw.SectionDecisionsEnactExciseReimbursementLawCases
