import TaxLaw.DwellingCreditPeriods
import TaxLaw.InvestmentFinancing

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

/-- Prior allowances recompute all displaced credits. Exclude past
    owners, additions at the two-thirds rate, and earlier recaptures.
    Compute overpayment interest for each affected due date separately. -/
structure HousingLoss where
  previousBasisUsed : Nat
  previousAdditional : Nat
  currentBasisUsed : Nat
  restoredCasualty : Nat := 0
  agencyWaivesSetAsideError : Bool := false
  deMinimisFloorWaiverWhileQualified : Bool := false
  /-- Sale of the entire measured interest. On a qualifying continuing
      sale use the post-sale building basis, disregarding the transfer. -/
  soldInterest : Bool := false
  expectsQualifiedRemainingUse : Bool := false
  lateDeficiencyNotice : Option Date := none
  partnerCountAfterSpousesCombined : Nat := 0
  irrevocablyElectedOut : Bool := false
  originalCreditsBeforeLimit : Nat
  priorRecaptureOfSameCredits : Nat := 0
  recomputed38 : List PriorAllowance
  overpaymentInterestByYear : List Nat
  allVintagesAndAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson

def largeHousingPartnership (q : HousingLoss) :=
  q.partnerCountAfterSpousesCombined ≥ 35 && !q.irrevocablyElectedOut
def priorOrdinaryBasis (q : HousingLoss) := q.previousBasisUsed-q.previousAdditional
def reductionSubjectTo42 (q : HousingLoss) (projectOK : Bool) :=
  let full := priorOrdinaryBasis q
  if q.soldInterest && !q.expectsQualifiedRemainingUse then full
  else if (q.deMinimisFloorWaiverWhileQualified && projectOK) || q.agencyWaivesSetAsideError then 0
  else if !projectOK then full-q.restoredCasualty
  else full-q.currentBasisUsed-q.restoredCasualty

-- Accelerated credit expressed in fifteenths, before form rounding.
def acceleratedFifteenths (year : Nat) :=
  if year ≤ 1 then 0 else min 5 (16-year)

def acceleratedHousingAmount (q : HousingLoss) (compliant : Bool) (year : Nat) :=
  let basis := priorOrdinaryBasis q
  let lost := reductionSubjectTo42 q compliant
  if basis == 0 then 0 else
    DRD.ratio (acceleratedFifteenths year*lost) (15*basis) q.originalCreditsBeforeLimit -
      q.priorRecaptureOfSameCredits

structure HousingRestitution where
  accelerated : Nat
  taxable : Nat
  interest : Nat
  unusedAdjustment : Nat
  deriving Repr, DecidableEq, ToJson

def taxForHousingLoss (q : HousingLoss) (compliant : Bool) (year : Nat)
    : Option HousingRestitution := do
  guard (q.allVintagesAndAdjustmentsVerified && priorAllowancesKnown q.recomputed38 &&
    q.previousAdditional ≤ q.previousBasisUsed &&
    q.recomputed38.length == q.overpaymentInterestByYear.length)
  let all := acceleratedHousingAmount q compliant year
  let used := if largeHousingPartnership q then all else netAllowanceChange q.recomputed38
  guard (used ≤ all)
  let interest := q.overpaymentInterestByYear.sum
  guard (used > 0 || interest == 0)
  return ⟨all,used,interest,all-used⟩

def housingDrop : HousingLoss :=
  {previousBasisUsed := 750000,previousAdditional := 250000,currentBasisUsed := 450000,
   originalCreditsBeforeLimit := 300000,recomputed38 := [⟨2024,18000,10000⟩],
   overpaymentInterestByYear := [450],allVintagesAndAdjustmentsVerified := true}

theorem loss_spends_growth_first :
    acceleratedHousingAmount {housingDrop with currentBasisUsed := 500000} true 11 = 0 ∧
    acceleratedHousingAmount housingDrop true 11 = 10000 ∧
    acceleratedHousingAmount housingDrop true 12 = 8000 ∧
    acceleratedHousingAmount housingDrop true 15 = 2000 ∧
    acceleratedHousingAmount housingDrop true 16 = 0 ∧
    acceleratedHousingAmount housingDrop false 11 = 100000 ∧
    taxForHousingLoss housingDrop true 11 = some ⟨10000,8000,450,2000⟩ :=
  by decide +kernel

theorem thirty_five_partners :
    taxForHousingLoss {housingDrop with partnerCountAfterSpousesCombined := 35} true 11 =
      some ⟨10000,10000,450,0⟩ ∧
    taxForHousingLoss {housingDrop with
      partnerCountAfterSpousesCombined := 35,irrevocablyElectedOut := true} true 11 =
      some ⟨10000,8000,450,2000⟩ := by decide +kernel

/-- Special nonprofit borrowing under §42(k). Supply AFR present value
    after excluding subsidized interest. General §49 qualification and
    binding loan terms must be established separately. -/
structure SubsidizedDebt where
  qualifiedNonprofitLender : Bool
  secured : Bool
  federalAgencyForbidsSecurityAndAssists : Bool
  proceedsAcquireOrImprove : Bool
  attributable : Nat
  governmentWrapReduction : Nat
  lenderDescribed49D4ii : Bool
  ceasesQualification : Option Date
  maturity : Date
  refinancedOrSold : Option Date
  paidInFull : Option Date
  annualRateNetSubsidyBP : Nat
  applicableFederalRateBP : Nat
  attributableValueAtAFR : Nat
  claimedNonprofitException : Bool
  /-- Recomputed prior years after excluding unpaid financing. -/
  prior : List PriorAllowance
  unusedAdjustment : Nat
  underpaymentInterest : Nat
  verified : Bool
  deriving Repr, ToJson, FromJson

def earlierHousingDate (a b : Date) := if a.stamp ≤ b.stamp then a else b
def lastRepaymentWindow (l : SubsidizedDebt) (start : Nat) : Date :=
  let compliance : Date := ⟨start+14,12,31⟩
  let extended : Date := ⟨start+29,12,31⟩
  let stop := if l.lenderDescribed49D4ii then compliance else
    earlierHousingDate (l.ceasesQualification.getD extended) extended
  California.Statute.plusDays 90 stop
def repaymentDeadline (l : SubsidizedDebt) (start : Nat) :=
  earlierHousingDate (earlierHousingDate l.maturity (l.refinancedOrSold.getD l.maturity))
    (lastRepaymentWindow l start)
def securedHousingLoan (q : SubsidizedDebt) :=
  q.secured || (q.federalAgencyForbidsSecurityAndAssists && q.proceedsAcquireOrImprove)
def nonprofitBasisTest (q : SubsidizedDebt) (basis : Nat) : Bool :=
  5*(q.attributable-q.governmentWrapReduction) ≤ 3*basis
def discountedLoan (q : SubsidizedDebt) : Bool :=
  q.annualRateNetSubsidyBP+100 < q.applicableFederalRateBP
def lenderTimingFailed (q : SubsidizedDebt) (start : Nat) :=
  let due := repaymentDeadline q start
  due.year ≤ 2025 && !q.paidInFull.any (fun d => d.stamp ≤ due.stamp)
def lenderFactsKnown (q : SubsidizedDebt) (first : Nat) :=
  q.verified && q.maturity.valid && q.ceasesQualification.all (·.valid) &&
  q.refinancedOrSold.all (·.valid) && q.paidInFull.all (·.valid) &&
  (repaymentDeadline q first).valid && q.governmentWrapReduction ≤ q.attributable &&
  priorAllowancesKnown q.prior
def deficiencyUnderK (q : SubsidizedDebt) (first : Nat) :=
  q.claimedNonprofitException && lenderTimingFailed q first &&
    (repaymentDeadline q first).year == 2025

def eligibleNonprofitDebt (q : SubsidizedDebt) (first basis : Nat) :=
  lenderFactsKnown q first && q.qualifiedNonprofitLender && securedHousingLoan q &&
    nonprofitBasisTest q basis && !lenderTimingFailed q first

structure DwellingClaim where
  property : AffordableProperty
  /-- Absence certifies no recapture, including unrecognized reductions
      in basis. §42(k) present-value and future-basis effects, if any,
      must already be reflected in the certified property amounts. -/
  recapture : Option HousingLoss := none
  nonprofitLoan : Option SubsidizedDebt := none
  deriving Repr, ToJson, FromJson

/-- Form 8609-A, line 16. Recapture on a sale of the whole
    measured interest removes its entire current credit. -/
def totalSaleWithoutRelief (x : DwellingClaim) :=
  x.recapture.any (fun a => a.soldInterest && !a.expectsQualifiedRemainingUse)

def creditToOwner (x : DwellingClaim) : Option HousingCurrent := do
  let r ← creditForPeriod x.property
  return if totalSaleWithoutRelief x then {r with taxpayerCredit := 0} else r

def currentRestitution (x : DwellingClaim) : Option HousingRestitution := do
  let h := x.property
  let j ← match x.recapture with
    | none => pure {accelerated := 0,taxable := 0,interest := 0,unusedAdjustment := 0}
    | some q => taxForHousingLoss q (projectComplies h) (housingPeriod h)
  let some l := x.nonprofitLoan | return j
  let first := startHousingPeriod h
  guard (lenderFactsKnown l first)
  if !deficiencyUnderK l first then return j
  let tax := netAllowanceChange l.prior
  guard (tax > 0 || l.underpaymentInterest == 0)
  return {j with
    taxable := j.taxable+tax,interest := j.interest+l.underpaymentInterest,
    unusedAdjustment := j.unusedAdjustment+l.unusedAdjustment}

def nonprofitExample : SubsidizedDebt :=
  ⟨true,true,false,true,650000,50000,true,none,⟨2035,1,1⟩,none,none,
   300,400,560000,true,[⟨2024,1000,900⟩],30,9,true⟩

set_option maxRecDepth 20000
theorem nonprofit_thresholds :
    nonprofitBasisTest nonprofitExample 1000000 = true ∧
    nonprofitBasisTest nonprofitExample 999999 = false ∧
    discountedLoan nonprofitExample = false ∧
    discountedLoan {nonprofitExample with annualRateNetSubsidyBP := 299} = true ∧
    (repaymentDeadline nonprofitExample 2010).stamp = 20250331 ∧
    deficiencyUnderK {nonprofitExample with paidInFull := some ⟨2025,3,31⟩} 2010 = false ∧
    deficiencyUnderK {nonprofitExample with paidInFull := some ⟨2025,4,1⟩} 2010 = true :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
