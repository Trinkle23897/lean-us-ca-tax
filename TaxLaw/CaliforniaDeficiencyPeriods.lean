import TaxLaw.DeficiencyPeriodRules
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AssessmentAndInformationQuestion where
  | ca19057 (facts : DeficiencyIssue)
  | ca19058 (facts : DeficiencyIssue)
  | ca19061 (facts : DeficiencyIssue)
  | ca19064 (facts : SubpoenaClock)
  | ca19066x5 (facts : DeficiencyIssue)
  | ca19087 (facts : MissingReturnCase)
  deriving Repr, ToJson, FromJson

def assessmentAndInformationPlan : AssessmentAndInformationQuestion → Plan Effect
  | .ca19057 x => ordinaryNoticeRows "19057" x
  | .ca19058 x => omissionPeriodRows "19058" x
  | .ca19061 x => furtherAssessmentRows "19061" x
  | .ca19064 x => subpoenaPeriodRows "19064" x
  | .ca19066x5 x => furtherAssessmentRows "19066.5" x
  | .ca19087 x => missingReturnRows "19087" x

abbrev assessmentAndInformationRule := readPlan assessmentAndInformationPlan
theorem assessmentAndInformation_cases (key : String) (x : AssessmentAndInformationQuestion) (v : Judgments Effect) :
    resolve (assessmentAndInformationRule key) x = some v ↔ permits (assessmentAndInformationRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
