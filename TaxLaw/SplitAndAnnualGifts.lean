import TaxLaw.GiftsToOneFamily

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SplitAndAnnualGiftsFacts where
  | secUS_2501 (facts : GiftSitus)
  | secUS_2502 (facts : RecipientYear)
  | secUS_2503 (facts : RecipientYear)
  | secUS_2504 (facts : RecipientYear)
  | secUS_2505 (facts : RecipientYear)
  | secUS_2511 (facts : GiftSitus)
  | secUS_2512 (facts : GiftSitus)
  | secUS_2513 (facts : RecipientYear)
  deriving Repr, ToJson, FromJson

def currentGiftsPlan : SplitAndAnnualGiftsFacts → Plan Effect
  | .secUS_2501 x => ⟨"US:2501",GiftSitus.entryRows x⟩
  | .secUS_2502 x => ⟨"US:2502",RecipientYear.taxRows x⟩
  | .secUS_2503 x => ⟨"US:2503",RecipientYear.items x⟩
  | .secUS_2504 x => ⟨"US:2504",RecipientYear.pastRows x⟩
  | .secUS_2505 x => ⟨"US:2505",RecipientYear.creditRows x⟩
  | .secUS_2511 x => ⟨"US:2511",GiftSitus.scopeRows x⟩
  | .secUS_2512 x => ⟨"US:2512",GiftSitus.valueRows x⟩
  | .secUS_2513 x => ⟨"US:2513",RecipientYear.filingRows x⟩

def currentGiftsRule := readPlan currentGiftsPlan
theorem currentGifts_cases (k : String) (x : SplitAndAnnualGiftsFacts) (v : Judgments Effect) :
    resolve (currentGiftsRule k) x = some v ↔ permits (currentGiftsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
