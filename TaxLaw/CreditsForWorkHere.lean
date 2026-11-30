import TaxLaw.IndividualLabElections

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CreditsInIndustry where
  | sec17052_12 (facts : PersonalResearch)
  | sec17053_75 (facts : StateCreditLaw.UnionClaim × StateCreditLaw.DuesRecord)
  | sec17053_99 (facts : Bool × StateCreditLaw.FilmConstruction)
  deriving Repr, ToJson, FromJson

def industryPlan : CreditsInIndustry → Plan Effect
  | .sec17052_12 x => ⟨"17052.12",individualResearchLines x⟩
  | .sec17053_75 x => ⟨"17053.75",unionCreditLines x⟩
  | .sec17053_99 x => ⟨"17053.99",constructionDuties x⟩

def workingCreditsRule := readPlan industryPlan
theorem workingCredits_cases (k : String) (x : CreditsInIndustry) (v : Judgments Effect) :
    resolve (workingCreditsRule k) x = some v ↔ permits (workingCreditsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
