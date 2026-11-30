import TaxLaw.FederalDonationsByParagraph

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FederalGiving where
  | secUS_170 (facts : DonationFile)
  deriving Repr, ToJson, FromJson

def federalGiftsPlan : FederalGiving → Plan Effect
  | .secUS_170 x => ⟨"US:170",giftRows170 x⟩

def donationRulesRule := readPlan federalGiftsPlan
theorem donationRules_cases (k : String) (x : FederalGiving) (v : Judgments Effect) :
    resolve (donationRulesRule k) x = some v ↔ permits (donationRulesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
