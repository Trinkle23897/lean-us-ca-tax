import TaxLaw.PaidTransferRecovery

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TransferRecoveryClausesFacts where
  | secUS_2201 (facts : TransferBase)
  | secUS_2204 (facts : DeficiencyRelease)
  | secUS_2207A (facts : TransferCollection)
  | secUS_2207B (facts : TransferCollection)
  deriving Repr, ToJson, FromJson

def paidTransfersPlan : TransferRecoveryClausesFacts → Plan Effect
  | .secUS_2201 x => ⟨"US:2201",specialScheduleLines x⟩
  | .secUS_2204 x => ⟨"US:2204",DeficiencyRelease.lines x⟩
  | .secUS_2207A x => ⟨"US:2207A",TransferCollection.qtip x⟩
  | .secUS_2207B x => ⟨"US:2207B",TransferCollection.retained x⟩

def paidTransfersRule := readPlan paidTransfersPlan
theorem paidTransfers_cases (k : String) (x : TransferRecoveryClausesFacts) (v : Judgments Effect) :
    resolve (paidTransfersRule k) x = some v ↔ permits (paidTransfersRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
