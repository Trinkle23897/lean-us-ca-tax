import TaxLaw.ReceiptReturns
namespace TaxLaw.ProtectedLawCases
open Lean

inductive Task where
  | deathReturn (facts : ProtectedLaw.InsuredFirm)
  | medicalRecovery (facts : ProtectedLaw.Recoveries)
  | ministerPay (facts : ProtectedLaw.ChurchEmployee)
  | retiredBasis (facts : ProtectedLaw.Sailor)
  | quarterReceipt (facts : ProtectedLaw.Portfolio)
  | textProtected (facts : ProtectedLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | deathReturn (r : ProtectedLaw.InsurerPaid)
  | medicalRecovery (r : HealthPay.Award)
  | ministerPay (r : ProtectedLaw.ClergyReturn)
  | retiredBasis (r : ProtectedLaw.Retiree)
  | quarterReceipt (r : ProtectedLaw.PortfolioTax)
  | textProtected (r : ProtectedLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .deathReturn q => toJson q
    | .medicalRecovery q => toJson q
    | .ministerPay q => toJson q
    | .retiredBasis q => toJson q
    | .quarterReceipt q => toJson q
    | .textProtected q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .deathReturn x => return .deathReturn (← ProtectedLaw.deathReturn x)
  | .medicalRecovery x => return .medicalRecovery (← ProtectedLaw.medicalReturn x)
  | .ministerPay x => return .ministerPay (← ProtectedLaw.clergy x)
  | .retiredBasis x => return .retiredBasis (← ProtectedLaw.retiredWithCost x)
  | .quarterReceipt x => return .quarterReceipt (← ProtectedLaw.portfolio2025 x)
  | .textProtected x => return .textProtected (ProtectedLaw.consequence x)
end TaxLaw.ProtectedLawCases
