import TaxLaw.AccountingArticles
namespace TaxLaw.AccountingYearCases
open Lean

inductive Task where
  | weekClock (facts : AccountingYear.Reference)
  | rateSplit15 (facts : AccountingYear.RateChange)
  | companyCalendar (facts : AccountingYear.PSC)
  | exporterPeriod (facts : AccountingYear.Export)
  | filingPeriod (facts : AccountingYear.ShortFacts)
  | shortApplication (facts : AccountingYear.ReliefClaim)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | weekClock (r : AccountingYear.Endpoints)
  | rateSplit15 (r : AccountingYear.MixedYear)
  | companyCalendar (r : AccountingYear.TestReport)
  | exporterPeriod (r : AccountingYear.VoteReport)
  | filingPeriod (r : AccountingYear.Filing)
  | shortApplication (r : AccountingYear.Reduction)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .weekClock q => toJson q
    | .rateSplit15 q => toJson q
    | .companyCalendar q => toJson q
    | .exporterPeriod q => toJson q
    | .filingPeriod q => toJson q
    | .shortApplication q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .weekClock x => return .weekClock (← AccountingYear.dates x)
  | .rateSplit15 x => return .rateSplit15 (← AccountingYear.transitionTax x)
  | .companyCalendar x => return .companyCalendar (← AccountingYear.services x)
  | .exporterPeriod x => return .exporterPeriod (← AccountingYear.disc x)
  | .filingPeriod x => return .filingPeriod (← AccountingYear.mandates x)
  | .shortApplication x => return .shortApplication (← AccountingYear.annualize x)
end TaxLaw.AccountingYearCases
