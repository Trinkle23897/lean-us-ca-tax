import TaxLaw.InterestThroughFundShares

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FundShareTaxPeriodsQuery where
  | code852 (x : InvestmentDividends)
  deriving Repr, FromJson, ToJson

def fundTaxAndReportsPlan : FundShareTaxPeriodsQuery → Plan Effect
  | .code852 x => ⟨"US:852",regulatoryDividendRules x⟩

abbrev fundTaxAndReportsRule := readPlan fundTaxAndReportsPlan
theorem fundTaxAndReports_cases (k : String) (q : FundShareTaxPeriodsQuery) (v : Judgments Effect) :
    resolve (fundTaxAndReportsRule k) q = some v ↔ permits (fundTaxAndReportsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
