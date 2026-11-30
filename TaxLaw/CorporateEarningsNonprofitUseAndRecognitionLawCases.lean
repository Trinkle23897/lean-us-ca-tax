import TaxLaw.CorporateEarningsNonprofitUseAndRecognitionExamples
namespace TaxLaw.CorporateEarningsNonprofitUseAndRecognitionLawCases
open Lean

inductive Task where
  | textCorporateEarningsNonprofitUseAndRecognition (facts : CorporateEarningsNonprofitUseAndRecognitionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textCorporateEarningsNonprofitUseAndRecognition (r : CorporateEarningsNonprofitUseAndRecognitionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textCorporateEarningsNonprofitUseAndRecognition q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textCorporateEarningsNonprofitUseAndRecognition x => return .textCorporateEarningsNonprofitUseAndRecognition (CorporateEarningsNonprofitUseAndRecognitionLaw.consequence x)
end TaxLaw.CorporateEarningsNonprofitUseAndRecognitionLawCases
