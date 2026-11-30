import TaxLaw.CorporateBranchProofs
namespace TaxLaw.CompanyGroupLawCases
open Lean

inductive Task where
  | interstateGroup (facts : CompanyGroupLaw.TwoTrades)
  | annualIssuer (facts : CompanyGroupLaw.PublicBusiness)
  | textCompanyGroup (facts : CompanyGroupLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | interstateGroup (r : Elections.Consolidation)
  | annualIssuer (r : CompanyGroupLaw.PublicReturn)
  | textCompanyGroup (r : CompanyGroupLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .interstateGroup q => toJson q
    | .annualIssuer q => toJson q
    | .textCompanyGroup q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .interstateGroup x => return .interstateGroup (← CompanyGroupLaw.combinedLiability x)
  | .annualIssuer x => return .annualIssuer (← CompanyGroupLaw.annualPublicTax x)
  | .textCompanyGroup x => return .textCompanyGroup (CompanyGroupLaw.consequence x)
end TaxLaw.CompanyGroupLawCases
