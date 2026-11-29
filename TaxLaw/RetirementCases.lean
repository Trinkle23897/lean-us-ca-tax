import TaxLaw.OptionTranche
import TaxLaw.RothDraw
import TaxLaw.ComparableAccounts
namespace TaxLaw.RetirementCases
open Lean

inductive Task where
  | empPurchase (facts : EmployeeStock.SaleReturn)
  | splitOption (facts : EmployeeStock.Mixed)
  | iraBasis (facts : Retirement.Flow)
  | iraDemand (facts : Retirement.Draw)
  | iraTransfer (facts : Retirement.Remittance)
  | iraExcess (facts : Retirement.Deposit)
  | rothFIFO (facts : Retirement.RothOwner)
  | planEmployee (facts : EmployeePlan.WorkerPlan)
  | planJob (facts : EmployeePlan.Job)
  | planADP (facts : EmployeePlan.Testing)
  | esopTransfers (facts : EmployeePlan.StockReview)
  | planFund (facts : EmployeePlan.Fund)
  | planAssets (facts : EmployeePlan.Redirect)
  | iraBreach (facts : EmployeePlan.AccountLoss)
  | pensionFunding (facts : EmployeePlan.Financials)
  | coverageALE (facts : EmployeePlan.CoverageYear)
  | benefitFailure (facts : EmployeePlan.Defaults)
  | benefitCompare (facts : EmployeePlan.EmployerAccount)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | empPurchase (r : EmployeeStock.Split)
  | splitOption (r : EmployeeStock.Executed)
  | iraBasis (r : Retirement.Posted)
  | iraDemand (r : Retirement.Notice)
  | iraTransfer (r : Retirement.FinalTransfer)
  | iraExcess (r : Retirement.AccountCaps)
  | rothFIFO (r : Retirement.RothTax)
  | planEmployee (r : EmployeePlan.Position)
  | planJob (r : EmployeePlan.Statement)
  | planADP (r : EmployeePlan.Failure)
  | esopTransfers (r : EmployeePlan.StockEffect)
  | planFund (r : EmployeePlan.WelfareEffect)
  | planAssets (r : EmployeePlan.Outflow)
  | iraBreach (r : EmployeePlan.OwnerLoss)
  | pensionFunding (r : EmployeePlan.Assessment)
  | coverageALE (r : EmployeePlan.CoverageCost)
  | benefitFailure (r : EmployeePlan.DailyCost)
  | benefitCompare (r : EmployeePlan.AccountsTax)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .empPurchase q => toJson q
    | .splitOption q => toJson q
    | .iraBasis q => toJson q
    | .iraDemand q => toJson q
    | .iraTransfer q => toJson q
    | .iraExcess q => toJson q
    | .rothFIFO q => toJson q
    | .planEmployee q => toJson q
    | .planJob q => toJson q
    | .planADP q => toJson q
    | .esopTransfers q => toJson q
    | .planFund q => toJson q
    | .planAssets q => toJson q
    | .iraBreach q => toJson q
    | .pensionFunding q => toJson q
    | .coverageALE q => toJson q
    | .benefitFailure q => toJson q
    | .benefitCompare q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .empPurchase x => return .empPurchase (← EmployeeStock.saleStatement x)
  | .splitOption x => return .splitOption (← EmployeeStock.divided x)
  | .iraBasis x => return .iraBasis (← Retirement.post x)
  | .iraDemand x => return .iraDemand (← Retirement.settleDraw x)
  | .iraTransfer x => return .iraTransfer (← Retirement.transfer x)
  | .iraExcess x => return .iraExcess (← Retirement.deposits x)
  | .rothFIFO x => return .rothFIFO (← Retirement.payRoth x)
  | .planEmployee x => return .planEmployee (← EmployeePlan.requirements x)
  | .planJob x => return .planJob (← EmployeePlan.payroll x)
  | .planADP x => return .planADP (← EmployeePlan.assessment x)
  | .esopTransfers x => return .esopTransfers (← EmployeePlan.planStock x)
  | .planFund x => return .planFund (← EmployeePlan.settleFund x)
  | .planAssets x => return .planAssets (← EmployeePlan.releaseFunds x)
  | .iraBreach x => return .iraBreach (← EmployeePlan.lose x)
  | .pensionFunding x => return .pensionFunding (← EmployeePlan.fundReview x)
  | .coverageALE x => return .coverageALE (← EmployeePlan.coverageAssessment x)
  | .benefitFailure x => return .benefitFailure (← EmployeePlan.form8928 x)
  | .benefitCompare x => return .benefitCompare (← EmployeePlan.compare x)
end TaxLaw.RetirementCases
