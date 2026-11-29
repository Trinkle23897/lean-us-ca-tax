import TaxLaw.ProceedsAndCounty
namespace TaxLaw.ReplacementLawCases
open Lean

inductive Task where
  | replacementClaim (facts : Rebuilding.Family)
  | landTaken (facts : Rebuilding.Land)
  | accountSales (facts : ReplacementLaw.Portfolio)
  | corporateDividend (facts : ReplacementLaw.CorporateLot)
  | textReplacement (facts : ReplacementLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | replacementClaim (r : Rebuilding.Filed)
  | landTaken (r : Rebuilding.LandTax)
  | accountSales (r : ReplacementLaw.AccountTax)
  | corporateDividend (r : ReplacementLaw.CorporateTax)
  | textReplacement (r : ReplacementLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .replacementClaim q => toJson q
    | .landTaken q => toJson q
    | .accountSales q => toJson q
    | .corporateDividend q => toJson q
    | .textReplacement q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .replacementClaim x => return .replacementClaim (← ReplacementLaw.twinHome x)
  | .landTaken x => return .landTaken (← ReplacementLaw.tender x)
  | .accountSales x => return .accountSales (← ReplacementLaw.sharesOnReturns x)
  | .corporateDividend x => return .corporateDividend (← ReplacementLaw.cashIssuer x)
  | .textReplacement x => return .textReplacement (ReplacementLaw.consequence x)
end TaxLaw.ReplacementLawCases
