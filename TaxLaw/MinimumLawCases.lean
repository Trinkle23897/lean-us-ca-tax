import TaxLaw.PriorCompanyCreditAndBEAT
namespace TaxLaw.MinimumLawCases
open Lean

inductive Task where
  | priorExercise (facts : MinimumLaw.OptionYears)
  | companyCredits (facts : MinimumLaw.CompanyYears)
  | textMinimum (facts : MinimumLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | priorExercise (r : Personal.Output)
  | companyCredits (r : MinimumLaw.CompanyAfter)
  | textMinimum (r : MinimumLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .priorExercise q => toJson q
    | .companyCredits q => toJson q
    | .textMinimum q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .priorExercise x => return .priorExercise (← MinimumLaw.fromShares x)
  | .companyCredits x => return .companyCredits (← MinimumLaw.companyWithCredits x)
  | .textMinimum x => return .textMinimum (MinimumLaw.consequence x)
end TaxLaw.MinimumLawCases
