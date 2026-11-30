import TaxLaw.FundDistributionsAcrossYears

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InvestmentDividendYearsQuery where
  | code851 (x : PortfolioTests)
  | code853 (x : ForeignTaxTransfer)
  | code853A (x : CreditBondDistribution)
  | code854 (x : ReportedDividends)
  | code855 (x : TaxLaw.Funds.Spill)
  | code858 (x : TaxLaw.Funds.Spill)
  | code859 (x : TaxLaw.Funds.Period)
  | code860 (x : DividendRemedy)
  deriving Repr, FromJson, ToJson

def regimeForInvestmentFundsPlan : InvestmentDividendYearsQuery → Plan Effect
  | .code851 x => ⟨"US:851",investmentStatusRules x⟩
  | .code853 x => ⟨"US:853",partnerForeignTax x⟩
  | .code853A x => ⟨"US:853A",distributedBondCredit x⟩
  | .code854 x => ⟨"US:854",eligibility854 x⟩
  | .code855 x => ⟨"US:855",fundSpillover x⟩
  | .code858 x => ⟨"US:858",trustSpillover x⟩
  | .code859 x => ⟨"US:859",calendarREIT x⟩
  | .code860 x => ⟨"US:860",correctingFundPayment x⟩

abbrev regimeForInvestmentFundsRule := readPlan regimeForInvestmentFundsPlan
theorem regimeForInvestmentFunds_cases (k : String) (q : InvestmentDividendYearsQuery) (v : Judgments Effect) :
    resolve (regimeForInvestmentFundsRule k) q = some v ↔ permits (regimeForInvestmentFundsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
