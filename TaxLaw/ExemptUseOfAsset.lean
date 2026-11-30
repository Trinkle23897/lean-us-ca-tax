import TaxLaw.DepreciableClasses

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive Lessee168 where
  | domestic | usAgency | state | tribal | exemptNon521 | foreignState | nonUS | foreignPassThrough
  | governmentCorporation | ordinaryCorporation
  deriving Repr, BEq, ToJson, FromJson

/-- Test one segment of the asset including improvements. For ownership
    through a partnership, give the segment attributable to this partner. -/
structure Lease168 where
  kind : Lessee168 := .domestic
  useGranted : Bool := false
  initialMonths : Nat := 0
  renewalMonths : Nat := 0
  atMarketOnRenewalMonths : Nat := 0
  sameDealServiceMonths : Nat := 0
  sameDealSuccessiveMonths : Nat := 0
  bond103 : Bool := false
  participatesInFinancing : Bool := false
  fixedOption : Bool := false
  priorUserSaleLeaseback : Bool := false
  withinThreeMonthsOfFirstUse : Bool := false
  predominantlyUBTI511 : Bool := false
  wholePropertyDisqualifiedPortionBP : Nat := 0
  totalGrossBeforeExclusions : Nat := 0
  taxableAfterExclusions : Nat := 0
  additionallyIncluded951 : Nat := 0
  whollyTaxable : Bool := false
  independentMajorityBoard : Bool := false
  formerlyExemptWithinFiveYears : Bool := false
  federalHomeLoanMortgageCorporation : Bool := false
  former501c12Waiver : Bool := false
  substantiallySimilarSuccessor : Bool := false
  serviceYear : Nat := 0
  memberSince : Nat := 0
  lastRecoveryYear : Nat := 0
  sameSovereign : Bool := false
  commonPurposeAndMembership : Bool := false
  commonControl : Bool := false
  maxCapitalOrProfitBP : Nat := 0
  avoidance : Bool := false
  participationIsRelatedOnly : Bool := false
  leasesThroughPassThrough : Bool := false
  ownsThroughMixedPartnership : Bool := false
  passThroughIsForeign : Bool := false
  usStatusEstablished : Bool := false
  constantAllocationEveryItem : Bool := false
  economicEffect : Bool := false
  maximumIncomeAndGainSharesEx704cBP : List Nat := []
  publicMarket : Bool := false
  domesticExemptOwnerGroups318BP : List Nat := []
  taxableControlElection : Bool := false
  exemptOwnerGainDividendsInterest : Nat := 0
  deriving Repr, ToJson, FromJson

namespace Lease168
def months (l : Lease168) (realty : Bool) :=
  l.initialMonths+l.sameDealServiceMonths+l.sameDealSuccessiveMonths+l.renewalMonths+
    if realty then 0 else l.atMarketOnRenewalMonths

def related (l : Lease168) :=
  l.sameSovereign || l.commonPurposeAndMembership || l.commonControl ||
    l.maxCapitalOrProfitBP≥5000 || l.avoidance

def countedHolders (l : Lease168) :=
  (l.domesticExemptOwnerGroups318BP.filter fun n => !l.publicMarket || n≥500).sum

def controlled (l : Lease168) := l.kind== .ordinaryCorporation && l.countedHolders≥5000
def partner (l : Lease168) := l.leasesThroughPassThrough || l.ownsThroughMixedPartnership
def presumed (l : Lease168) := l.partner && l.passThroughIsForeign && !l.usStatusEstablished
def abroad (l : Lease168) := l.kind== .nonUS || l.kind== .foreignState || l.presumed
def taxedAbroad (l : Lease168) :=
  l.abroad && 2*(l.taxableAfterExclusions+l.additionallyIncluded951)>l.totalGrossBeforeExclusions
def taxableUtility (l : Lease168) :=
  l.kind== .governmentCorporation && l.whollyTaxable && l.independentMajorityBoard
def former (l : Lease168) :=
  l.formerlyExemptWithinFiveYears && !l.federalHomeLoanMortgageCorporation &&
     !l.former501c12Waiver && (l.useGranted || l.partner)

def exemptTenant (l : Lease168) :=
  l.kind== .usAgency || l.kind== .state || l.kind== .tribal || l.kind== .exemptNon521 ||
  (l.kind== .governmentCorporation && !l.taxableUtility) ||
  (l.abroad && !l.taxedAbroad) || l.former ||
  (l.partner && l.controlled && !l.taxableControlElection)

def leaseback (l : Lease168) := l.priorUserSaleLeaseback && !l.withinThreeMonthsOfFirstUse
def relevant (l : Lease168) := !l.participationIsRelatedOnly || l.related
def disqualified (l : Lease168) :=
  l.months true>240 ||
  (l.relevant && ((l.bond103 && l.participatesInFinancing) || l.fixedOption || l.leaseback))

def technologyBar (l : Lease168) := l.bond103 || (l.relevant && l.leaseback) || l.kind== .usAgency

def short (l : Lease168) (realty : Bool) (c : Nat) :=
  let term := l.months realty
  term<36 && (realty || c==0 || 10*term<max 120 (3*c))

def allocationOK (l : Lease168) := l.constantAllocationEveryItem && l.economicEffect
def propertyShare (l : Lease168) := l.maximumIncomeAndGainSharesEx704cBP.foldl max 0

def exemptUse (l : Lease168) (x : RecoveryAsset) :=
  let realty := x.gds==330 || x.gds==468
  let simpleTech := x.technology && !l.technologyBar &&
     l.months false - min 24 l.atMarketOnRenewalMonths ≤ 60
  l.exemptTenant && !l.predominantlyUBTI511 &&
    ((l.useGranted && !l.short realty x.classLifeMonths && !simpleTech &&
        (!realty || (l.disqualified && l.wholePropertyDisqualifiedPortionBP>3500))) ||
     (l.ownsThroughMixedPartnership && !l.allocationOK && l.propertyShare>0))

def lines (l : Lease168) (x : RecoveryAsset) : List EstimateLine :=
  let r := x.gds==330 || x.gds==468
  let m := l.months r
  let ok := l.exemptUse x
  let t := metTest
  let k := fun a => t (l.kind==a)
  let u := t l.exemptTenant
  let leased := l.useGranted && l.exemptTenant
  let d := leased && r && l.disqualified
  let within := t (l.priorUserSaleLeaseback && l.withinThreeMonthsOfFirstUse)
  let tech := leased && x.technology
  let year := max l.serviceYear l.memberSince
  let waived := l.former501c12Waiver
  let alloc := l.ownsThroughMixedPartnership && l.exemptTenant
  let p := rateAtRow (l.partner && l.exemptTenant) l.propertyShare 10000
  let elected := l.controlled && l.taxableControlElection
  [t ok,t (ok && !r),t (ok && r),t d,t (d && l.bond103 && l.participatesInFinancing && l.relevant),
   t (d && l.relevant && l.fixedOption),numbers (d && m>240) m,t (d && l.relevant && l.leaseback),
   rateAtRow (d && ok) l.wholePropertyDisqualifiedPortionBP 10000,
   taxLine (r && leased) "Include improvements.",within,
   taxLine (leased && l.short r x.classLifeMonths) "Short lease exception.",
   t (l.short r x.classLifeMonths),t (m<36),t (10*m<max 120 (3*x.classLifeMonths)),
   t (r || x.classLifeMonths==0),t l.predominantlyUBTI511,t r,
   u,t (l.kind== .state || l.kind== .usAgency || (l.kind== .governmentCorporation && !l.taxableUtility)),
   k .exemptNon521,t (l.abroad && !l.taxedAbroad),k .tribal,taxLine (l.kind== .tribal) "Like a State.",
   t l.taxedAbroad,baseLine l.abroad l.taxableAfterExclusions,baseLine l.abroad l.additionallyIncluded951,
   baseLine l.abroad l.totalGrossBeforeExclusions,t l.abroad,k .foreignState,k .nonUS,k .foreignPassThrough,
   t l.taxableUtility,t l.whollyTaxable,t l.independentMajorityBoard,t l.former,t waived,
   numbers waived year ++ numbers waived (l.lastRecoveryYear+15),taxLine waived "Waiver irrevocable.",
   t (l.former && l.substantiallySimilarSuccessor),numbers l.former year,numbers leased l.serviceYear,
   numbers l.partner year,numbers (tech && !l.technologyBar && m-min 24 l.atMarketOnRenewalMonths≤60)
     (m-min 24 l.atMarketOnRenewalMonths),t (tech && l.technologyBar),t (tech && l.bond103),
   t (tech && l.relevant && l.leaseback),t (tech && l.kind== .usAgency),within,
   t l.related,t l.sameSovereign,taxLine l.sameSovereign "Compare individual sovereigns.",
   t (l.commonPurposeAndMembership || l.commonControl),t l.commonPurposeAndMembership,t l.commonControl,
   rateAtRow (l.maxCapitalOrProfitBP≥5000) l.maxCapitalOrProfitBP 10000,
   taxLine l.related "Aggregate for ownership.",t l.avoidance,t l.partner,p,t l.leasesThroughPassThrough,
   t l.presumed,t (alloc && !l.allocationOK),t alloc,t (alloc && !l.allocationOK),
   rateAtRow (alloc && !l.allocationOK && ok) l.propertyShare 10000,t l.allocationOK,
   t l.constantAllocationEveryItem,t l.economicEffect,taxLine alloc "Omit §704(c) items.",p,p,
   taxLine alloc "Disregard §514.",t l.partner,t (l.controlled && !elected),t elected,
   taxLine elected "Treat entity as taxable in paragraphs (5) and (6).",
   baseLine elected l.exemptOwnerGainDividendsInterest,taxLine elected "Irrevocable for all holders.",
   t l.controlled,rateAtRow l.publicMarket l.countedHolders 10000,
   rateAtRow l.controlled l.countedHolders 10000,t alloc,taxLine alloc "Apply guaranteed payment regulation.",
   taxLine alloc "Apply segregation regulation.",t l.useGranted,taxLine ok "Apply §168(h) regulations."]
end Lease168

def disqualifiedBuilding (bp : Nat) : Lease168 :=
  {kind:= .state,initialMonths:=241,useGranted:=true,wholePropertyDisqualifiedPortionBP:=bp}

theorem strictly_more_than_thirty_five :
    (disqualifiedBuilding 3500).exemptUse (livingRent 800)=false ∧
    (disqualifiedBuilding 3501).exemptUse (livingRent 800)=true := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
