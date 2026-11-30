import TaxLaw.InvestmentCompanyDividends

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Resident treatment of the ordinary interest dividend. State ordinary
    dividend and exempt-interest components must recombine to the same
    total payment. Fund-level taxable income and exempt status are separate. -/
structure InterestDividendBooks where
  federal : InvestmentDividends
  california : RegulatedCompanyBase
  stateReport : Mutual.Filing
  commonHolderOrdinaryDividend : Nat
  interestComponentsVerified : Bool
  deriving Repr, ToJson, FromJson

structure TaxedFundAndInterest where
  federalFund : Bill
  stateFund : Bill
  holderExemptUS : Nat
  holderExemptCA : Nat
  scheduleCAInterestAdjustment : Int
  deriving Repr, ToJson, DecidableEq

def interestDividendBoth (q : InterestDividendBooks) : Option TaxedFundAndInterest := do
  let x := q.federal
  let c := q.california
  let h := q.stateReport
  let e := x.interestReport
  let amounts := fun (f : Mutual.Filing) => f.quarters.map (fun r => (r.assets,r.otherRIC))
  guard (q.interestComponentsVerified && Mutual.coherent h && amounts e == amounts h &&
    e.paidPostDecember == h.paidPostDecember && (c.exemptDividendPaid == 0 || Mutual.eligible h) &&
    c.interestExemptIfIndividual == h.fundIncomeExempt && c.disallowed24360bOr24425 == h.disallowedCostsAndPremium &&
    paid c.base+c.exemptDividendPaid == paid x.company+x.exemptDividend &&
    max e.individualReported h.individualReported <= q.commonHolderOrdinaryDividend)
  let federal ← taxableFund852 x
  let california ← ricInterestBill c
  let us := Mutual.corrected e
  let ca := Mutual.corrected h
  return ⟨federal,california,us,ca,(us:Int)-ca⟩

def municipalFundBothRule (k : String) (q : InterestDividendBooks) : Option (Resolution TaxedFundAndInterest) :=
  if ["US:852","24871","17145"].contains k then
    (interestDividendBoth q).map (fun r => .onlyWhen true r r) else none

theorem municipalFundBoth_cases (k : String) (q : InterestDividendBooks) (v : TaxedFundAndInterest) :
    resolve (municipalFundBothRule k) q = some v ↔ permits (municipalFundBothRule k) q v :=
  prescribed_effect _ _ _

def differingTaxFreeAmounts : InterestDividendBooks :=
  let us := paidNetInterest 90000
  let ca := {us.company with
    ordinaryPaid2025 := 430000, ordinaryCompanyIncomeBeforeDividendsAndFailureDeductionsCA := 600000}
  let report := {us.interestReport with fundIncomeExempt := 60000, reportedAggregate := 60000, individualReported := 6000}
  ⟨us,⟨ca,true,60000,0,60000,60000⟩,report,54000,true⟩

theorem interest_report_changes_fund_and_holder_computations_separately :
    (interestDividendBoth differingTaxFreeAmounts).map
      (fun x => (x.federalFund.total,x.stateFund.total,x.scheduleCAInterestAdjustment)) =
       some (12600,6188,3000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
