import TaxLaw.LossTypeAndSecurityBasis

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DisasterLossAndLoan where
  | secUS_165 (facts : ProofOfLoss165)
  | secUS_166 (facts : LossOfLoan)
  deriving Repr, ToJson, FromJson

def disasterLedgerPlan : DisasterLossAndLoan → Plan Effect
  | .secUS_165 x => ⟨"US:165",reasons165 x⟩
  | .secUS_166 x => ⟨"US:166",lossOfNote166 x⟩

def disasterLedgerRule := readPlan disasterLedgerPlan
theorem disasterLedger_cases (k : String) (x : DisasterLossAndLoan) (v : Judgments Effect) :
    resolve (disasterLedgerRule k) x = some v ↔ permits (disasterLedgerRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
