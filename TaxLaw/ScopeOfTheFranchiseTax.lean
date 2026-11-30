import TaxLaw.FederalIncorporationForCompanies
import TaxLaw.EntitiesFilingAsCorporations
import TaxLaw.SourcingInvestmentReturns

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CorporateDefinitions where
  | tax23003 (x : TaxLaw.Conform.Numbered × String × Bool)
  | tax23031 (x : String)
  | tax23038 (x : CorporateDesignation)
  | tax23038z5 (x : TradingCompany)
  | tax23040z1 (x : SourceOfInvestment)
  | tax23041 (x : TaxLaw.Conform.CompanyPeriod)
  | tax23042 (x : TaxLaw.Conform.CompanyPeriod)
  | tax23045 (x : TaxLaw.Conform.Policy × TaxLaw.DefinitionLaw.Charges)
  | tax23045z6 (x : TaxLaw.DefinitionLaw.Work)
  | tax23046z5 (x : Bool × Bool × Bool)
  | tax23051z5 (x : IncorporatedCompanyRule)
  | tax23051z7 (x : Pre1987Corporation)
  | tax23058 (x : TaxLaw.Conform.Dates)
  | tax23060 (x : String × Bool)
  deriving Repr, FromJson, ToJson

def firmMeaningPlan : CorporateDefinitions → Plan Effect
  | .tax23003 x => ⟨"23003",numberedCorpRows x⟩
  | .tax23031 x => ⟨"23031",agencyNameRows x⟩
  | .tax23038 x => ⟨"23038",corporationDefinitionRows x⟩
  | .tax23038z5 x => ⟨"23038.5",partnershipCompanyRows x⟩
  | .tax23040z1 x => ⟨"23040.1",corporateSitusRows x⟩
  | .tax23041 x => ⟨"23041",companyPeriodRows false x⟩
  | .tax23042 x => ⟨"23042",companyPeriodRows true x⟩
  | .tax23045 x => ⟨"23045",corporatePolicyRows x⟩
  | .tax23045z6 x => ⟨"23045.6",employerPersonRows x⟩
  | .tax23046z5 x => ⟨"23046.5",conventionsForCorporateTax x⟩
  | .tax23051z5 x => ⟨"23051.5",versionCompanyRows x⟩
  | .tax23051z7 x => ⟨"23051.7",olderCorporationRows x⟩
  | .tax23058 x => ⟨"23058",corporationActDates x⟩
  | .tax23060 x => ⟨"23060",relatedPartLaws x⟩

abbrev firmMeaningRule := readPlan firmMeaningPlan
theorem firmMeaning_cases (k : String) (q : CorporateDefinitions) (v : Judgments Effect) :
    resolve (firmMeaningRule k) q = some v ↔ permits (firmMeaningRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
