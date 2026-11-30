import TaxLaw.MinimumForIndividualEmployer

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IndividualFundingDutyQuery where
  | code430 (x : CompanyPensionFunding)
  deriving Repr, FromJson, ToJson

def targetOfSingleSponsorPlan : IndividualFundingDutyQuery → Plan Effect
  | .code430 x => ⟨"US:430",singleFunding2025Rows x⟩

abbrev targetOfSingleSponsorRule := readPlan targetOfSingleSponsorPlan
theorem targetOfSingleSponsor_cases (k : String) (q : IndividualFundingDutyQuery) (v : Judgments Effect) :
    resolve (targetOfSingleSponsorRule k) q = some v ↔ permits (targetOfSingleSponsorRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
