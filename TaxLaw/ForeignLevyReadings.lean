import TaxLaw.CreditFromProduction

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ForeignPaymentIssue where
  | authorized901 (x : ForeignLevy)
  | replace903 (x : ForeignLevy)
  | paidYear905 (x : TaxPaymentProof)
  | deny908 (x : GroupCooperation)
  | suspend909 (x : SplitOwnership)
  | operations999 (x : GroupCooperation)
  deriving Repr, FromJson, ToJson

def overseasTaxPaymentPlan : ForeignPaymentIssue → Plan Effect
  | .authorized901 x => ⟨"US:901",allowance901Rows x⟩
  | .replace903 x => ⟨"US:903",replacementTaxRows x⟩
  | .paidYear905 x => ⟨"US:905",foreignPaymentRows x⟩
  | .deny908 x => ⟨"US:908",cooperationReduction x⟩
  | .suspend909 x => ⟨"US:909",separationRows x⟩
  | .operations999 x => ⟨"US:999",operations999Rows x⟩

abbrev overseasTaxPaymentRule := readPlan overseasTaxPaymentPlan
theorem overseasTaxPayment_cases (k : String) (q : ForeignPaymentIssue) (v : Judgments Effect) :
    resolve (overseasTaxPaymentRule k) q = some v ↔ permits (overseasTaxPaymentRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
