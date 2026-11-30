import TaxLaw.CorporateEarningsReplacementInCaliforniaExamples
namespace TaxLaw.CorporateEarningsReplacementInCaliforniaLawCases
open Lean

inductive Task where
  | textCorporateEarningsReplacementInCalifornia (facts : CorporateEarningsReplacementInCaliforniaLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textCorporateEarningsReplacementInCalifornia (r : CorporateEarningsReplacementInCaliforniaLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textCorporateEarningsReplacementInCalifornia q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textCorporateEarningsReplacementInCalifornia x => return .textCorporateEarningsReplacementInCalifornia (CorporateEarningsReplacementInCaliforniaLaw.consequence x)
end TaxLaw.CorporateEarningsReplacementInCaliforniaLawCases
