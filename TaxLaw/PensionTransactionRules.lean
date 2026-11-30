import TaxLaw.TransactionsOfBenefitTrusts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive BenefitTransaction where
  | secUS_503 (facts : FiduciaryLaw.Notices)
  | sec17635 (facts : FiduciaryLaw.Notices)
  | sec17637 (facts : FiduciaryLaw.Notices)
  | sec17639 (facts : FiduciaryLaw.Notices)
  | sec17640 (facts : FiduciaryLaw.Notices)
  | sec17651 (facts : FiduciaryLaw.Unrelated)
  | secUS_511 (facts : EntityIncomeLaw.Status511 × Nat)
  deriving Repr, ToJson, FromJson

def benefitTransactionPlan : BenefitTransaction → Plan Effect
  | .secUS_503 x => ⟨"US:503",section503Lines x⟩
  | .sec17635 x => ⟨"17635",denialLines true x⟩
  | .sec17637 x => ⟨"17637",dealingLines true x⟩
  | .sec17639 x => ⟨"17639",certificateLines true x⟩
  | .sec17640 x => ⟨"17640",approvalLines true x⟩
  | .sec17651 x => ⟨"17651",trust17651 x⟩
  | .secUS_511 x => ⟨"US:511",unrelated511 x⟩

def benefitTransactionRule := readPlan benefitTransactionPlan
theorem benefitTransaction_cases (k : String) (x : BenefitTransaction) (v : Judgments Effect) :
    resolve (benefitTransactionRule k) x = some v ↔ permits (benefitTransactionRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
