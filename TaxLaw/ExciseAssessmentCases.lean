import TaxLaw.CollectionPeriod
namespace TaxLaw.ExciseAssessmentCases
open Lean

inductive Task where
  | additionalPeriod (facts : ExciseAssessment.ServedOn)
  | severityFee (facts : ExciseAssessment.WasteFee)
  | twoApplications (facts : ExciseAssessment.Emergency)
  | weeklyFuel (facts : ExciseAssessment.Weekly)
  | handlingPenalty (facts : ExciseAssessment.Handling)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | additionalPeriod (r : ExciseAssessment.SurchargeWindow)
  | severityFee (r : ExciseAssessment.Exposure)
  | twoApplications (r : ExciseAssessment.Remedies)
  | weeklyFuel (r : ExciseAssessment.Consequences)
  | handlingPenalty (r : ExciseAssessment.Combined)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .additionalPeriod q => toJson q
    | .severityFee q => toJson q
    | .twoApplications q => toJson q
    | .weeklyFuel q => toJson q
    | .handlingPenalty q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .additionalPeriod x => return .additionalPeriod (← ExciseAssessment.compareBoth x)
  | .severityFee x => return .severityFee (← ExciseAssessment.hazardFee x)
  | .twoApplications x => return .twoApplications (← ExciseAssessment.hearingOn x)
  | .weeklyFuel x => return .weeklyFuel (← ExciseAssessment.install x)
  | .handlingPenalty x => return .handlingPenalty (← ExciseAssessment.assessed x)
end TaxLaw.ExciseAssessmentCases
