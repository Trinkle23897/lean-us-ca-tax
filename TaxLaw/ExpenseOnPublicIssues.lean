import TaxLaw.ExemptionComponents
import TaxLaw.CostOfExemptIncome
import TaxLaw.DepositInterest

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open BondLaw

structure ExemptFinancing where
  directCost : Cost
  parsonage : Bool
  fund : FundSlice
  issuerShare : SmallIssuerShare
  conduit : Conduit
  measuredSecurity : MeasuredBasis
  portfolioCost : BondLaw.Funding
  charity145 : Bool := false
  transition141 : Bool := false
  deriving Repr, ToJson, FromJson

def datedObligation265 (x : ExemptFinancing) : Option MeasuredBasis :=
  (testLots x.conduit).map fun q => {x.measuredSecurity with qualified265b3:=q}

def expense265 (x : ExemptFinancing) : List EstimateLine :=
  let c := x.directCost
  let classification := c.classOfCost
  let cost := fun (use : Bool) => baseLine use (deniedCost false c)
  let carry := fun (k : FundingCost) =>
    classification== .carryExemptBond k false || classification== .carryExemptBond k true
  let short := carry .shortSaleBySeller
  let other := carry .collateralUsedByAnother
  let cash := classification== .carryExemptBond .shortSaleBySeller true
  let house := c.solelyMilitaryOrExemptParsonageAllowanceForHomeInterestOrTax
  let fund := fundCost x.fund
  let b := x.portfolioCost
  let bank := financial b.institution
  let denial := bankExpense b
  let interest := addingInterest b.expense
  let m := x.measuredSecurity
  let traced := m.principalDisallowedUnder265a>0 && m.whollyExemptOrHolderYearRICExemptDistribution
  let q := x.conduit
  let d := q.unified
  let renewal := d.anyRefundInIssue
  let valid := testLots q
  let ok := valid==some true
  let exceptPrivate := d.charityOrRefundOfPre19860808NonDevelopmentNonPrivateLoan
  let after := d.issued.valid && d.issued.stamp>19860807
  let small := decide (d.anticipatedExemptAfterGroupAndShares≤ceiling265 d)
  let s := x.issuerShare
  let alloc := s.multiplePublicBeneficiaries && s.reasonableIrrevocableAgreementByAllBeforeIssue
  let different := reliefYears d.issued.year
  let parts := qualifiedPortions q
  let t := metTest
  let path := fun pred => t (renewal && d.refund.any pred)
  [cost true,cost (classification== .nonInterestToExemptNonInterest || classification== .producingWhollyExemptInterest212),
   cost (short || other || carry .debt),
   fractionAtRow (x.fund.regulatedAndDistributedIncluding855 && fund.isSome) (fund.getD (0,1)),
   cost (match classification with | .carryShares r _ paid => r && paid | _ => false),
   t (short || other),cost (short || other),cost short,cost other,t cash,t cash,t cash,
   baseLine cash 0,baseLine house 0,t (house && !x.parsonage),t (house && x.parsonage),
   fractionAtRow (bank && denial.isSome) ((denial.map (·.denied265)).getD (0,1)) ++
      missingEstimate (bank && denial.isNone) "Reconcile asset averages and interest already allocated.",
   rateAtRow (bank && denial.isSome) (basisSplit b.average).1 (50*b.average.all265),
   fractionLine bank (basisSplit b.average).1 50,baseLine bank b.average.all265,
   numbers (ok && m.dateAcquired>19860807) 19860807,
   t ok ++ missingEstimate valid.isNone "Establish issuer group and separate lots.",
   t (after && small),t (!d.privateActivity || exceptPrivate),t d.designated,
   t exceptPrivate,t (exceptPrivate && x.charity145),t (exceptPrivate && !x.charity145),
   baseLine small (ceiling265 d),
   t (s.anyExemptNonCharityPrivateOrCoveredTransitionDebt || s.currentRefundOnlyOutstanding>0),
   t (s.anyExemptNonCharityPrivateOrCoveredTransitionDebt && !x.transition141),t x.transition141,
   baseLine (s.currentRefundOnlyOutstanding>0) (min s.currentRefundOnlyOutstanding s.anticipated),
   t s.multiplePublicBeneficiaries,t alloc,t alloc,knownDollars (if alloc then chargedShare s else none),
   baseLine true (ceiling265 d),t (automatic d && ok),
   path (·.currentRefundOnlyAndFullyCoveredByOutstanding),path (·.averageNotLaterWeightedByIssuePrice),
   path (·.dueWithinThirtyYearsOfOriginal),path (·.originalAndRefundedAverageAtMostThreeYears),
   taxLine (renewal && d.aggregateFaceOfIssue>ceiling265 d) "Designation barred for this refunding issue.",
   t renewal,t (d.aggregateFaceOfIssue>ceiling265 d),knownDollars (chargedShare s),
   t s.thisIssuerOrAgent,t s.subordinateOrItsAgent,t s.statutoryAntiAvoidanceGrouping,
   t (q.directOrIndirectComposite && !parts),t (bankEligible d),
   t (!q.separateLots.isEmpty && q.separateLots.all bankEligible),baseLine different (ceiling265 d),
   t (different && x.charity145),t parts,t parts,t (parts && perBorrower q),
   t parts,numbers parts q.allFinancingLoansTo.length,t parts,
   t bank,knownDollars (if bank then interest.map (·.1) else none),
   t m.whollyExemptOrHolderYearRICExemptDistribution,t bank,
   t (b.institution.acceptsDepositsFromPublicInOrdinaryCourse && b.institution.stateOrFederalFinancialSupervision),
   t b.institution.corporation585a2,t traced,baseLine bank b.expense.alreadyDisallowed265a,
   baseLine traced (tracedBasis m),taxLine true "Apply disallowance before interest capitalization under §263A.",
   fractionLine (bank && b.average.specialAfter>0) (shifted b.average) 50,
   rateAtRow bank 2 100,numbers renewal m.originalIssueYearThroughRefundChain]

def pooledExpense265 (year : Nat) : ExemptFinancing :=
  {directCost:=costAlloc false 0,parsonage:=false,fund:=⟨false,0,0,0,0⟩,
   issuerShare:=⟨true,false,false,20000000,false,0,false,false,0⟩,
   conduit:=poolPair year,measuredSecurity:=⟨true,20120101,year,false,10000,0⟩,
   portfolioCost:=portfolio}

theorem pooled_issues_keep_original_date :
    (datedObligation265 (pooledExpense265 2010)).map treatedDate=some 19860807 ∧
    (datedObligation265 (pooledExpense265 2011)).map treatedDate=some 20120101 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
