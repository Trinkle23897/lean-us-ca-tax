import TaxLaw.CorporateSituations
namespace TaxLaw.EnterpriseLawCases
open Lean

inductive Task where
  | checkedIssuer (facts : EnterpriseLaw.Firm)
  | textEnterprise (facts : EnterpriseLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | checkedIssuer (r : EnterpriseLaw.CompanyResult)
  | textEnterprise (r : EnterpriseLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .checkedIssuer q => toJson q
    | .textEnterprise q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .checkedIssuer x => return .checkedIssuer (← EnterpriseLaw.corporation x)
  | .textEnterprise x => return .textEnterprise (EnterpriseLaw.consequence x)
end TaxLaw.EnterpriseLawCases
