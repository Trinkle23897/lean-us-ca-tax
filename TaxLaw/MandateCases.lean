import TaxLaw.CoverageLetters
namespace TaxLaw.MandateCases
open Lean

inductive Task where
  | insuranceMonths (facts : Mandated.Coverage)
  | coverageNotices (facts : Mandated.ReportFacts)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | insuranceMonths (r : Mandated.Effects)
  | coverageNotices (r : Mandated.Notices)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .insuranceMonths q => toJson q
    | .coverageNotices q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .insuranceMonths x => return .insuranceMonths (← Mandated.includeCoverage x)
  | .coverageNotices x => return .coverageNotices (← Mandated.notify x)
end TaxLaw.MandateCases
