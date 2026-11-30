import TaxLaw.CorporateEarningsAmountsFromEmployerPlansExamples
namespace TaxLaw.CorporateEarningsAmountsFromEmployerPlansLawCases
open Lean

inductive Task where
  | textCorporateEarningsAmountsFromEmployerPlans (facts : CorporateEarningsAmountsFromEmployerPlansLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textCorporateEarningsAmountsFromEmployerPlans (r : CorporateEarningsAmountsFromEmployerPlansLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textCorporateEarningsAmountsFromEmployerPlans q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textCorporateEarningsAmountsFromEmployerPlans x => return .textCorporateEarningsAmountsFromEmployerPlans (CorporateEarningsAmountsFromEmployerPlansLaw.consequence x)
end TaxLaw.CorporateEarningsAmountsFromEmployerPlansLawCases
