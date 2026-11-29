import TaxLaw.OneDistributionOnBothReturns
namespace TaxLaw.FiduciaryLawCases
open Lean

inductive Task where
  | interestTransfer (facts : FiduciaryLaw.InterestReturn)
  | ownership (facts : FiduciaryLaw.TwoPersons)
  | textFiduciary (facts : FiduciaryLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | interestTransfer (r : FiduciaryLaw.BothReturns)
  | ownership (r : FiduciaryLaw.OwnerBills)
  | textFiduciary (r : FiduciaryLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .interestTransfer q => toJson q
    | .ownership q => toJson q
    | .textFiduciary q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .interestTransfer x => return .interestTransfer (← FiduciaryLaw.beneficiaryTax x)
  | .ownership x => return .ownership (← FiduciaryLaw.grantorAndHolder x)
  | .textFiduciary x => return .textFiduciary (FiduciaryLaw.consequence x)
end TaxLaw.FiduciaryLawCases
