import TaxLaw.ArcherDisposition

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IndividualSavingsDeductionsFacts where
  | secUS_216 (facts : Housing216)
  | secUS_219 (facts : Contribution219)
  | secUS_220 (facts : ArcherRecord)
  | secUS_221 (facts : Borrower221)
  deriving Repr, ToJson, FromJson

def familyContributionsPlan : IndividualSavingsDeductionsFacts → Plan Effect
  | .secUS_216 x => ⟨"US:216",lines216 x⟩
  | .secUS_219 x => ⟨"US:219",Contribution219.lines x⟩
  | .secUS_220 x => ⟨"US:220",ArcherRecord.lines x⟩
  | .secUS_221 x => ⟨"US:221",lines221 x⟩

def familyContributionsRule := readPlan familyContributionsPlan
theorem familyContributions_cases (k : String) (x : IndividualSavingsDeductionsFacts) (v : Judgments Effect) :
    resolve (familyContributionsRule k) x = some v ↔ permits (familyContributionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
