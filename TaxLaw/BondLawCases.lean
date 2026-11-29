import TaxLaw.InterestInBusiness
namespace TaxLaw.BondLawCases
open Lean

inductive Task where
  | financedInterest (facts : BondLaw.PrivateCase)
  | localIssuerBank (facts : BondLaw.Depository)
  | noticeAndHolder (facts : BondLaw.DocumentedHolder)
  | textBond (facts : BondLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | financedInterest (r : BondLaw.HolderReturn)
  | localIssuerBank (r : BondLaw.BankTaxes)
  | noticeAndHolder (r : BondLaw.ReviewedHolder)
  | textBond (r : BondLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .financedInterest q => toJson q
    | .localIssuerBank q => toJson q
    | .noticeAndHolder q => toJson q
    | .textBond q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .financedInterest x => return .financedInterest (← BondLaw.privateIncome x)
  | .localIssuerBank x => return .localIssuerBank (← BondLaw.bankReturn x)
  | .noticeAndHolder x => return .noticeAndHolder (← BondLaw.checkedNotice x)
  | .textBond x => return .textBond (BondLaw.consequence x)
end TaxLaw.BondLawCases
