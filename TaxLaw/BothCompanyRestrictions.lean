import TaxLaw.InterestOnTakeoverBorrowing
import TaxLaw.CompanyPreferenceAdjustments

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CompanyDisallowance where
  | us269 (x : AdvantageClaim)
  | tax24431 (x : AdvantageClaim)
  | us271 (x : CampaignLoan)
  | tax24434 (x : CampaignLoan)
  | us279 (x : AcquisitionBorrowing)
  | tax24438 (x : AcquisitionBorrowing)
  | us291 (x : CompanyPreferenceYear)
  | tax24449 (x : CompanyPreferenceYear)
  deriving Repr, FromJson, ToJson

def companyDisallowancePlan : CompanyDisallowance → Plan Effect
  | .us269 x => ⟨"US:269",acquiredBenefitRows false x⟩
  | .tax24431 x => ⟨"24431",acquiredBenefitRows true x⟩
  | .us271 x => ⟨"US:271",campaignRows false x⟩
  | .tax24434 x => ⟨"24434",campaignRows true x⟩
  | .us279 x => ⟨"US:279",acquisitionInterestRows false x⟩
  | .tax24438 x => ⟨"24438",acquisitionInterestRows true x⟩
  | .us291 x => ⟨"US:291",preferenceResults false x⟩
  | .tax24449 x => ⟨"24449",preferenceResults true x⟩

abbrev companyDisallowanceRule := readPlan companyDisallowancePlan
theorem companyDisallowance_cases (k : String) (q : CompanyDisallowance) (v : Judgments Effect) :
    resolve (companyDisallowanceRule k) q = some v ↔ permits (companyDisallowanceRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
