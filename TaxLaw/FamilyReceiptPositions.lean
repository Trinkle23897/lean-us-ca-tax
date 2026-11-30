import TaxLaw.BenefitsWithPriorPayment

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FamilyInclusion where
  | secUS_1341 (facts : RestoreTax)
  | sec17049 (facts : RestoreTax)
  | sec17052_6 (facts : HouseholdService)
  | sec17052_25 (facts : AdoptionYear)
  | sec17082 (facts : Listed.ING)
  | sec17085 (facts : EarlyAccount)
  | sec17085_7 (facts : EarlyAccount)
  | secUS_86 (facts : SocialSupplement)
  | sec17087 (facts : SocialSupplement)
  | sec17087_5 (facts : Listed.EntityRule)
  | sec17088 (facts : Listed.EntityRule)
  | sec17091 (facts : ReceiptsLaw.Agreement)
  deriving Repr, ToJson, FromJson

def familyReceipts : FamilyInclusion → Plan Effect
  | .secUS_1341 x => ⟨"US:1341",restorationRows false x⟩
  | .sec17049 x => ⟨"17049",restorationRows true x⟩
  | .sec17052_6 x => ⟨"17052.6",caregiverRows x⟩
  | .sec17052_25 x => ⟨"17052.25",adoptedRows x⟩
  | .sec17082 x => ⟨"17082",incompleteGiftRows x⟩
  | .sec17085 x => ⟨"17085",annuityReceiptLines false x⟩
  | .sec17085_7 x => ⟨"17085.7",annuityReceiptLines true x⟩
  | .secUS_86 x => ⟨"US:86",socialRows false x⟩
  | .sec17087 x => ⟨"17087",socialRows true x⟩
  | .sec17087_5 x => ⟨"17087.5",receiptRoutes false x⟩
  | .sec17088 x => ⟨"17088",receiptRoutes true x⟩
  | .sec17091 x => ⟨"17091",stateMaintenance x⟩

def householdReceiptsRule := readPlan familyReceipts
theorem householdReceipts_cases (k : String) (x : FamilyInclusion) (v : Judgments Effect) :
    resolve (householdReceiptsRule k) x = some v ↔ permits (householdReceiptsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
