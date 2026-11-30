import TaxLaw.ParagraphsOfCrossBorderMinima

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive MinimumCorporateTests where
  | secUS_56A (facts : BookComparison)
  | secUS_59 (facts : PersonalAndCorporate59)
  | secUS_59A (facts : PaymentSurvey)
  deriving Repr, ToJson, FromJson

def corporateBooksPlan : MinimumCorporateTests → Plan Effect
  | .secUS_56A x => ⟨"US:56A",bookParagraphs x⟩
  | .secUS_59 x => ⟨"US:59",paragraphs59 x⟩
  | .secUS_59A x => ⟨"US:59A",beatParagraphs x⟩

def bookMinimumRule := readPlan corporateBooksPlan
theorem bookMinimum_cases (k : String) (x : MinimumCorporateTests) (v : Judgments Effect) :
    resolve (bookMinimumRule k) x = some v ↔ permits (bookMinimumRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
