import TaxLaw.ShortSaleAndCostBasis
import TaxLaw.MutualReturnDeductions
import TaxLaw.AcquisitionRestraints

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def site280 (q : Overhead.Site) : List EstimateLine :=
  let v := CompanyGroupLaw.treatedSite q
  let result := v.getD none
  let ok := result.isSome
  [metTest ok ++ missingEstimate v.isNone "Reconcile prior statutory exception before allocating to land.",
   baseLine ok 0,baseLine ok q.demolitionCosts,baseLine ok q.netLoss,knownDollars (result.map Prod.snd)]

def member277 (x : Overhead.Organization) : List EstimateLine :=
  let cap := Overhead.capped x
  let v := Overhead.organization x
  [baseLine cap v.1 ++ baseLine cap v.2.1 ++ taxLine cap "Disallow §§243 and 245 deductions.",
   metTest (x.memberServicesPrimaryAndTaxable && !cap),metTest x.subjectToSubchapterHOrL,
   metTest x.special456BeforeOctober91969OrAffiliate,metTest x.fullYearExchangeOrMarket,
   metTest x.primaryNewsGatheringAndDistributionToMembers]

def siteBeforeHousing : Overhead.Site := ⟨true,35000,5000,0,40000⟩
def membershipExample : Overhead.Organization := ⟨true,false,false,false,false,30000,38000,500⟩

structure CorporatePayments280 where
  period : CompanyGroupLaw.ProfessionalYear
  compensationInOwnerGross : Nat
  gainBetweenOwnerAndCorporation : Nat := 0
  dividendsToOwner : Nat := 0
  lossCarryAttributedToPayments : Nat := 0
  ownerUnder269A : Bool := true
  deriving Repr, ToJson, FromJson

def payments280 (q : CorporatePayments280) : List EstimateLine :=
  let x := q.period.facts
  let v := (CompanyGroupLaw.ownerCost false q.period).getD none
  let ok := v.isSome
  let failed := ok && !Overhead.meetsMinimum x
  let m := x.monthsDeferral
  let p := q.period.deferralForAnnualLimit
  let cap := min (95*x.aggregatePrior3ATI) (100*x.aggregatePrior3Payments)
  let money := baseLine ok
  let amt := fun (f : CompanyGroupLaw.AmountsPaid → Nat) =>
     fractionLine failed ((v.map f).getD 0) m
  let nondef := x.monthsYear-m
  [metTest failed,metTest x.effective444ElectionForPSC,metTest failed,
   amt (·.allowedNumerator),amt (·.toNextYearNumerator),metTest ok,metTest (ok && !failed),
   fractionLine ok (x.precedingPaid*x.precedingDeferralMonths) x.precedingMonths,
   fractionLine ok x.precedingPaid x.precedingMonths,numbers ok x.precedingDeferralMonths,
   fractionLine ok (cap*x.currentDeferralATI) (100*x.aggregatePrior3ATI),
   rateAtRow ok cap (100*x.aggregatePrior3ATI),money x.aggregatePrior3Payments,money x.aggregatePrior3ATI,
   fractionLine failed (p*x.monthsYear) m,baseLine failed p,fractionLine failed (p*nondef) m,
   fractionLine failed p m,numbers failed nondef,taxLine x.effective444ElectionForPSC "Block NOL carrybacks to or from this year.",
   metTest ok,baseLine q.ownerUnder269A q.compensationInOwnerGross,money q.gainBetweenOwnerAndCorporation,
   money q.dividendsToOwner,metTest q.ownerUnder269A,numbers ok m,numbers ok nondef,money x.currentDeferralATI,
   money q.compensationInOwnerGross,money q.lossCarryAttributedToPayments,metTest x.effective444ElectionForPSC]

def deferralExample : CorporatePayments280 :=
  {period:=CompanyGroupLaw.serviceCase 12000,compensationInOwnerGross:=60000}

theorem extra_capital_after_razing (s : Overhead.Site) :
    (Overhead.newSite s).2=s.landBasis+(Overhead.newSite s).1 := rfl

end TaxLaw.IncomeDeductionsLaw
