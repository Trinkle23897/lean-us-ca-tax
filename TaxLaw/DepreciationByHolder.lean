import TaxLaw.LeasesAndBeneficiaries
import TaxLaw.ShareLeasesAndFutureInterests
import TaxLaw.IncomeForecastMethod

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure Asset167 where
  holder : Machine.Allocation
  heldInBusiness : Bool := true
  producesIncome : Bool := false
  leasedWhenPurchased : Bool := false
  under168 : Bool := false
  hasTermInterest1001 : Bool := false
  relatedRemainder267 : Bool := false
  excluded273 : Bool := false
  strippedStockDividend : Bool := false
  termCreatedOrPurchased : California.Date := ⟨2025,1,1⟩
  periodEnd : California.Date := ⟨2025,12,31⟩
  termBasis : Nat := 0
  remainderBasis : Nat := 0
  allowanceUnderDToThisTaxpayer : Nat := 0
  exemptRemainderman : Bool := false
  foreignWithoutECI : Bool := false
  definedSoftware : Bool := false
  property197e4BCD : Bool := false
  right197e6 : Bool := false
  amortizable197 : Bool := false
  taxExemptLeaseMonths : Option Nat := none
  film : IncomeForecast
  musicElectionYear : Option Nat := none
  paidToCreateOrAcquireMusicalComposition : Bool := false
  capitalCharge : Nat := 0
  creativeExpenses : Bool := false
  simplified263A : Bool := false
  domesticExploration : Bool := false
  geoExpenses : Nat := 0
  productionDailyGroup : Nat := 0
  last2005ReceiptsGroup : Nat := 0
  excludedBy613Ad4FifteenIgnoringD2 : Bool := false
  yearsSinceExpense : Nat := 0
  abandoned : Bool := false
  improvements611 : Bool := false
  deriving Repr, ToJson, FromJson

def interests167 (p : Asset167) : CompanyGroupLaw.LeasePeriod :=
  ⟨p.hasTermInterest1001,p.termCreatedOrPurchased,p.periodEnd,p.relatedRemainder267,
   p.excluded273,p.strippedStockDividend,p.exemptRemainderman,p.foreignWithoutECI,false,
   p.holder.allowance,p.allowanceUnderDToThisTaxpayer⟩

def termBlocked (p : Asset167) := CompanyGroupLaw.smallerTerm (interests167 p)

def geoPeriod (p : Asset167) : Nat :=
  if p.productionDailyGroup≥500000 && p.last2005ReceiptsGroup>1000000000 &&
     p.excludedBy613Ad4FifteenIgnoringD2 then 84 else 24

-- Calendar-year expenses deemed incurred at the midpoint.
def chargeableGeoMonths (i months : Nat) :=
  min months (12*(i+1)-6) - min months (12*i-6)

theorem geo_exhausted_in_period :
    ((List.range 8).map (fun i => chargeableGeoMonths i 84)).sum = 84 ∧
    ((List.range 3).map (fun i => chargeableGeoMonths i 24)).sum = 24 := by decide

def holder167 (p : Asset167) : List EstimateLine :=
  let x := {p.holder with usedInBusinessOrHeldToProduceIncome := p.heldInBusiness || p.producesIncome}
  let split := ExpenseLaw.apportioned false x
  let future := CompanyGroupLaw.futureBasis (interests167 p)
  let valid := !p.hasTermInterest1001 || future.isSome
  let dis := split.isSome && valid && termBlocked p
  let eligible := split.isSome && valid && !dis
  let lease := eligible && p.leasedWhenPurchased
  let cut := dis && (p.exemptRemainderman || p.foreignWithoutECI)
  let ab := split.getD (0,0)
  let software := eligible && p.definedSoftware && !p.amortizable197
  let taxExempt := p.taxExemptLeaseMonths.isSome
  let leaseQuarters := 5*p.taxExemptLeaseMonths.getD 0
  let composition := p.paidToCreateOrAcquireMusicalComposition
  let excluded := p.creativeExpenses || p.simplified263A || p.amortizable197
  let elected := p.musicElectionYear.any (fun n => n≥2006 && n≤2010)
  let music := elected && composition && !excluded && p.capitalCharge>0
  let oil := p.domesticExploration
  let g := geoPeriod p
  let annual := fractionLine oil (chargeableGeoMonths p.yearsSinceExpense g*p.geoExpenses) g
  let integrated := oil && g==84
  [baseLine eligible x.allowance,metTest p.heldInBusiness,metTest p.producesIncome,
   taxLine (eligible && p.under168) "Use §168.",baseLine eligible x.totalAdjustedBasis,
   metTest lease,baseLine lease 0,baseLine lease x.totalAdjustedBasis,
   baseLine eligible ab.1 ++ baseLine eligible ab.2,
   baseLine dis 0 ++ missingEstimate (!valid) "Check the date of the term interest.",metTest p.excluded273,metTest p.strippedStockDividend,baseLine dis x.allowance,
   baseLine dis (p.termBasis-x.allowance),
   baseLine (dis && !cut) (p.remainderBasis+(future.getD (0,0,0)).2.2),
   baseLine cut p.remainderBasis,metTest (dis && p.exemptRemainderman),metTest (dis && p.foreignWithoutECI),
   baseLine dis p.allowanceUnderDToThisTaxpayer,metTest (termBlocked p),
   metTest p.hasTermInterest1001,metTest p.relatedRemainder267,taxLine dis "Apply implementing regulations.",
   fractionLine software (4*x.totalAdjustedBasis) (max 144 leaseQuarters),metTest software,
   rateAtRow (software && taxExempt) (max 144 leaseQuarters) 4,
   taxLine (eligible && p.property197e4BCD) "Use the prescribed method." ++
     rateAtRow (eligible && p.property197e4BCD && taxExempt) leaseQuarters 4,
   fractionLine (eligible && p.right197e6) x.totalAdjustedBasis 108] ++
   forecast167 p.film ++
  [metTest music,metTest composition,baseLine (composition && p.capitalCharge>0) p.capitalCharge,
   fractionLine music p.capitalCharge 60,taxLine music "Exclusive recovery from service month.",
   metTest composition,metTest composition,metTest (composition && excluded),
   metTest (composition && p.creativeExpenses),metTest (composition && p.simplified263A),
   metTest (composition && p.amortizable197),metTest elected,
   taxLine (p.musicElectionYear.any (·>2010)) "Election closed.",
   annual,numbers oil (chargeableGeoMonths p.yearsSinceExpense g),
   taxLine oil "No additional depreciation.",taxLine (oil && p.abandoned) "Continue on same schedule." ++
     fractionLine (oil && p.abandoned) (chargeableGeoMonths p.yearsSinceExpense g*p.geoExpenses) g,
   numbers integrated 84,metTest integrated,metTest (oil && p.productionDailyGroup≥500000),
   metTest (oil && p.last2005ReceiptsGroup>1000000000),
   metTest (oil && p.excludedBy613Ad4FifteenIgnoringD2),rateAtRow oil 15 100,
   taxLine oil "Ignore §613A(d)(2) when classifying.",numbers oil p.productionDailyGroup ++
     baseLine oil p.last2005ReceiptsGroup,taxLine p.improvements611 "See §611.",
   taxLine p.amortizable197 "See §197."]

def assetOwner : Asset167 :=
  {holder:=⟨.trust (some 4000) 5000,true,20000,8000⟩,film:=film167 60011}

theorem owner_position_count (p : Asset167) : (holder167 p).length=93 := rfl

end TaxLaw.IncomeDeductionsLaw
