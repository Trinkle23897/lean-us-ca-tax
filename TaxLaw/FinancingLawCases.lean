import TaxLaw.IssueAndProject
namespace TaxLaw.FinancingLawCases
open Lean

inductive Task where
  | interestSale (facts : FinancingLaw.Selling)
  | offerTax (facts : FinancingLaw.ConditionalPurchase)
  | leaseIssue (facts : FinancingLaw.RenterIssue)
  | buildTax (facts : FinancingLaw.CorporationProject)
  | textFinancing (facts : FinancingLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | interestSale (r : Issue.Consequence)
  | offerTax (r : FinancingLaw.Applied25)
  | leaseIssue (r : FinancingLaw.OccupiedIssue)
  | buildTax (r : FinancingLaw.Sponsor)
  | textFinancing (r : FinancingLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .interestSale q => toJson q
    | .offerTax q => toJson q
    | .leaseIssue q => toJson q
    | .buildTax q => toJson q
    | .textFinancing q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .interestSale x => return .interestSale (← FinancingLaw.withInterest x)
  | .offerTax x => return .offerTax (← FinancingLaw.buyHome x)
  | .leaseIssue x => return .leaseIssue (← FinancingLaw.recordTenancy x)
  | .buildTax x => return .buildTax (← FinancingLaw.companyProject x)
  | .textFinancing x => return .textFinancing (FinancingLaw.consequence x)
end TaxLaw.FinancingLawCases
