import TaxLaw.TrustDeposits
namespace TaxLaw.EmploymentTaxes
open Lean

inductive Task where
  | splitFICA (facts : Payroll.Jobs)
  | credits940 (facts : Payroll.UI)
  | assessClass (facts : Payroll.Reclassify)
  | railroadPay (facts : Payroll.Journey)
  | retentionClaim (facts : Payroll.Retention)
  | familyHelp (facts : Payroll.HomePay)
  | heldBenefit (facts : Payroll.Payment)
  | allocationTips (facts : Payroll.Dining)
  | depositDeadline (facts : Payroll.Delay)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | splitFICA (r : Payroll.CashFlow)
  | credits940 (r : Payroll.FUTA)
  | assessClass (r : Payroll.Reclassified)
  | railroadPay (r : Payroll.Tracks)
  | retentionClaim (r : Payroll.Assessment)
  | familyHelp (r : Payroll.HomeTax)
  | heldBenefit (r : Payroll.PensionHeld)
  | allocationTips (r : Payroll.TipAccount)
  | depositDeadline (r : Payroll.Arrears)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .splitFICA q => toJson q
    | .credits940 q => toJson q
    | .assessClass q => toJson q
    | .railroadPay q => toJson q
    | .retentionClaim q => toJson q
    | .familyHelp q => toJson q
    | .heldBenefit q => toJson q
    | .allocationTips q => toJson q
    | .depositDeadline q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .splitFICA x => return .splitFICA (← Payroll.jointReturn x)
  | .credits940 x => return .credits940 (← Payroll.form940 x)
  | .assessClass x => return .assessClass (← Payroll.classifyFailure x)
  | .railroadPay x => return .railroadPay (← Payroll.tickets x)
  | .retentionClaim x => return .retentionClaim (← Payroll.screenERC x)
  | .familyHelp x => return .familyHelp (← Payroll.payHome x)
  | .heldBenefit x => return .heldBenefit (← Payroll.retirementPayment x)
  | .allocationTips x => return .allocationTips (← Payroll.diningTips x)
  | .depositDeadline x => return .depositDeadline (← Payroll.assess x)
end TaxLaw.EmploymentTaxes
