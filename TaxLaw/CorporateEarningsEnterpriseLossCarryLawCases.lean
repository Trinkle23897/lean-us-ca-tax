import TaxLaw.CorporateEarningsEnterpriseLossCarryExamples
namespace TaxLaw.CorporateEarningsEnterpriseLossCarryLawCases
open Lean

inductive Task where
  | textCorporateEarningsEnterpriseLossCarry (facts : CorporateEarningsEnterpriseLossCarryLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textCorporateEarningsEnterpriseLossCarry (r : CorporateEarningsEnterpriseLossCarryLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textCorporateEarningsEnterpriseLossCarry q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textCorporateEarningsEnterpriseLossCarry x => return .textCorporateEarningsEnterpriseLossCarry (CorporateEarningsEnterpriseLossCarryLaw.consequence x)
end TaxLaw.CorporateEarningsEnterpriseLossCarryLawCases
