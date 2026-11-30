import TaxLaw.RemittanceMethodPenalties
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DealerAndFuelAdvancesQuestion where
  | ca6470 (facts : PrepaymentAccount)
  | ca6471 (facts : PrepaymentAccount)
  | ca6471x4 (facts : PrepaymentAccount)
  | ca6471x6 (facts : PrepaymentAccount)
  | ca6472 (facts : PrepaymentAccount)
  | ca6473 (facts : PrepaymentAccount)
  | ca6474 (facts : PrepaymentAccount)
  | ca6476 (facts : PrepaymentAccount)
  | ca6477 (facts : PrepaymentAccount)
  | ca6478 (facts : PrepaymentAccount)
  | ca6479 (facts : PrepaymentAccount)
  | ca7659 (facts : PrepaymentAccount)
  | ca7659x1 (facts : PrepaymentAccount)
  | ca7659x2 (facts : PrepaymentAccount)
  | ca7659x3 (facts : PrepaymentAccount)
  | ca7659x4 (facts : PrepaymentAccount)
  | ca7659x5 (facts : PrepaymentAccount)
  | ca7659x6 (facts : PrepaymentAccount)
  | ca7659x7 (facts : PrepaymentAccount)
  | ca7659x8 (facts : PrepaymentAccount)
  deriving Repr, ToJson, FromJson

def dealerAndFuelAdvancesPlan : DealerAndFuelAdvancesQuestion → Plan Effect
  | .ca6470 x => salesAdvanceRows "6470" x
  | .ca6471 x => salesAdvanceRows "6471" x
  | .ca6471x4 x => salesAdvanceRows "6471.4" x
  | .ca6471x6 x => salesAdvanceRows "6471.6" x
  | .ca6472 x => salesAdvanceRows "6472" x
  | .ca6473 x => salesAdvanceRows "6473" x
  | .ca6474 x => salesAdvanceRows "6474" x
  | .ca6476 x => prepaymentFaultRows "6476" x
  | .ca6477 x => prepaymentFaultRows "6477" x
  | .ca6478 x => prepaymentFaultRows "6478" x
  | .ca6479 x => salesAdvanceRows "6479" x
  | .ca7659 x => motorAdvanceRows "7659" x
  | .ca7659x1 x => motorAdvanceRows "7659.1" x
  | .ca7659x2 x => motorAdvanceRows "7659.2" x
  | .ca7659x3 x => motorAdvanceRows "7659.3" x
  | .ca7659x4 x => motorAdvanceRows "7659.4" x
  | .ca7659x5 x => prepaymentFaultRows "7659.5" x
  | .ca7659x6 x => prepaymentFaultRows "7659.6" x
  | .ca7659x7 x => prepaymentFaultRows "7659.7" x
  | .ca7659x8 x => motorAdvanceRows "7659.8" x

abbrev dealerAndFuelAdvancesRule := readPlan dealerAndFuelAdvancesPlan
theorem dealerAndFuelAdvances_cases (key : String) (x : DealerAndFuelAdvancesQuestion) (v : Judgments Effect) :
    resolve (dealerAndFuelAdvancesRule key) x = some v ↔ permits (dealerAndFuelAdvancesRule key) x v :=
  prescribed_effect _ _ _

inductive ElectronicAndAdvancePaymentQuestion where
  | ca30190 (facts : EFTAccount)
  | ca32260 (facts : EFTAccount)
  | ca40067 (facts : EFTAccount)
  | ca41060 (facts : EFTAccount)
  | ca43170 (facts : EFTAccount)
  | ca45160 (facts : EFTAccount)
  | ca46160 (facts : EFTAccount)
  | ca50112x7 (facts : EFTAccount)
  | ca55050 (facts : EFTAccount)
  | ca60250 (facts : EFTAccount)
  | ca7659x9 (facts : EFTAccount)
  | ca8760 (facts : EFTAccount)
  | ca6479x3 (facts : EFTAccount)
  deriving Repr, ToJson, FromJson

def electronicAndAdvancePaymentPlan : ElectronicAndAdvancePaymentQuestion → Plan Effect
  | .ca30190 x => electronicRemittanceRows "30190" "30201" "articles beginning at §30181" x
  | .ca32260 x => electronicRemittanceRows "32260" "32271" "articles beginning at §32251" x
  | .ca40067 x => electronicRemittanceRows "40067" "40071" "articles beginning at §40051 and §40061" x
  | .ca41060 x => electronicRemittanceRows "41060" "41070" "articles beginning at §41050" x
  | .ca43170 x => electronicRemittanceRows "43170" "43201" "articles beginning at §43151" x
  | .ca45160 x => electronicRemittanceRows "45160" "45201" "articles beginning at §45151" x
  | .ca46160 x => electronicRemittanceRows "46160" "46201" "articles beginning at §46151" x
  | .ca50112x7 x => electronicRemittanceRows "50112.7" "50113" "articles beginning at §50109" x
  | .ca55050 x => electronicRemittanceRows "55050" "55061" "the fee's payment provisions" x
  | .ca60250 x => electronicRemittanceRows "60250" "60310" "articles beginning at §60201" x
  | .ca7659x9 x => electronicRemittanceRows "7659.9" "7670" "articles beginning at §7651 and §7659" x
  | .ca8760 x => electronicRemittanceRows "8760" "8776" "articles beginning at §8751" x
  | .ca6479x3 x => electronicRemittanceRows "6479.3" "6481" "articles beginning at §6451 and §6470" x

abbrev electronicAndAdvancePaymentRule := readPlan electronicAndAdvancePaymentPlan
theorem electronicAndAdvancePayment_cases (key : String) (x : ElectronicAndAdvancePaymentQuestion) (v : Judgments Effect) :
    resolve (electronicAndAdvancePaymentRule key) x = some v ↔ permits (electronicAndAdvancePaymentRule key) x v :=
  prescribed_effect _ _ _

inductive SalesElectronicFilingQuestion where
  | ca6479x31 (facts : SalesDocument)
  | ca6479x4 (facts : TransferFailure)
  | ca6479x5 (facts : BankOrder)
  deriving Repr, ToJson, FromJson

def salesElectronicFilingPlan : SalesElectronicFilingQuestion → Plan Effect
  | .ca6479x31 x => salesElectronicRows "6479.31" x
  | .ca6479x4 x => salesMethodRelief "6479.4" x
  | .ca6479x5 x => routeRows "6479.5" "6479.3" x

abbrev salesElectronicFilingRule := readPlan salesElectronicFilingPlan
theorem salesElectronicFiling_cases (key : String) (x : SalesElectronicFilingQuestion) (v : Judgments Effect) :
    resolve (salesElectronicFilingRule key) x = some v ↔ permits (salesElectronicFilingRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
