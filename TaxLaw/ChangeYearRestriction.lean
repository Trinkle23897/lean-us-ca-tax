import TaxLaw.AdjustedEquityForLosses

namespace TaxLaw.CorporateEarningsLaw
open Lean
open EnterpriseLaw (MeasuringYear)

structure CompanyChange where
  owners : OwnershipTest
  valuation : EquityFor382
  court : Option CourtReduction := none
  previousCourtRelief : Bool := false
  -- Immediately after the change. Combine related and concert
  -- groups and exclude §501(c)(9) associations under §382(n).
  treasury : Option AnnualTaxLaw.Rescue := none
  continuedTwoYears : Bool
  deriving Repr, ToJson, FromJson
def stockDate (c : CompanyChange) := c.owners.window.day
def secondInCourt (c : CompanyChange) := repeatedCourtShift c.owners.window c.previousCourtRelief
def exemptInCourt (c : CompanyChange) := !secondInCourt c && c.court.any eligibleCourtOwners
def reviewedEquity (c : CompanyChange) :=
  let regular := equityAfterCorrections c.valuation (stockDate c)
  match c.court with
  | some k => if !exemptInCourt c && k.courtReorganizationOrDebtStockExchange
      then valueAfterCancellation k else regular
  | none => regular
def validChange (c : CompanyChange) (nubil : Bool) :=
  let d := stockDate c
  validHistory c.owners nubil && validEquityValue c.valuation d &&
    c.court.all (validCourtReduction · d) &&
    (!c.previousCourtRelief || c.owners.window.previousChange.any (fun p => (ISO.afterMonths p 24).valid)) &&
    c.treasury.all (fun p => max p.highestValueMillionths p.highestVoteMillionths ≤ 1000000)

structure AllocationAtClose where
  incomeThroughDate : Nat
  nolThroughDate : Nat
  deriving Repr, ToJson, FromJson

-- One ownership test. Income excludes increases under §382(h)(5),
-- limited RBIL, and other specially allocated items. Enter §172(d)
-- modified amounts and any effective, coordinated books election.
structure LossLimitFacts where
  company : CompanyChange
  measured : MeasuringYear
  full52WeekYear : Bool := false
  recognition : Recognitions
  incomeForAllocation : Nat
  changeYearNetLoss : Nat := 0
  priorOperatingLoss : Nat := 0
  disallowedInterest : Nat := 0
  excessCreditsOrCapital383 : Bool := false
  closingElection : Option AllocationAtClose := none
  unabsorbedOrdinary : Nat := 0
  unabsorbedSpecial : Nat := 0
  limitedLossOffsetBeforeCredits : Nat := 0
  earlierVintageLossesUnused : Nat := 0
  disallowedBuiltInCapital : Nat := 0
  disallowedBuiltInOrdinary : Nat := 0
  attributesRegulatoryAdjustmentsAndCourtInterestRecomputationConfirmed : Bool
  deriving Repr, ToJson, FromJson

def beforeDays382 (x : LossLimitFacts) :=
  civilDay (stockDate x.company)+1-civilDay x.measured.begins
def afterDays382 (x : LossLimitFacts) := calendarDays381 x.measured-beforeDays382 x
def divisor382 (x : LossLimitFacts) :=
  let days := calendarDays381 x.measured
  if x.full52WeekYear then days else max 365 days
def priorAllocation382 (x : LossLimitFacts) : AllocationAtClose :=
  let portion := DRD.ratio (beforeDays382 x) (calendarDays381 x.measured)
  x.closingElection.getD ⟨portion x.incomeForAllocation,portion x.changeYearNetLoss⟩
def actualRBIG (x : LossLimitFacts) := builtInIncrease x.recognition (stockDate x.company) x.measured false
def actual338Gain (x : LossLimitFacts) := deemedPurchaseIncrease x.recognition (stockDate x.company) x.measured
def actualRBIL (x : LossLimitFacts) := builtInRestriction x.recognition (stockDate x.company) x.measured
def operatingLossCompany (x : LossLimitFacts) :=
  x.priorOperatingLoss+x.changeYearNetLoss > 0 || unrealizedLoss x.recognition.position > 0
def lossCorporateStatus (x : LossLimitFacts) (state : Bool) :=
  operatingLossCompany x || (!state && x.disallowedInterest > 0)

def validLimitFacts (x : LossLimitFacts) :=
  let d := stockDate x.company
  let sameYear := x.measured.begins.stamp ≤ d.stamp
  x.attributesRegulatoryAdjustmentsAndCourtInterestRecomputationConfirmed &&
    validChange x.company (unrealizedLoss x.recognition.position > 0) &&
    (x.priorOperatingLoss == 0 || x.company.owners.window.firstLossOrCreditYearStart.isSome) &&
    validRecognitions x.recognition && EnterpriseLaw.annualPeriod x.measured &&
    d.stamp ≤ x.measured.ends.stamp &&
    (!sameYear || (x.measured.begins == x.company.owners.window.changeYearStart &&
        x.unabsorbedOrdinary+x.unabsorbedSpecial == 0)) &&
    (sameYear || x.closingElection.isNone) &&
    (!x.full52WeekYear || calendarDays381 x.measured == 364) &&
    x.closingElection.all (fun a => a.incomeThroughDate ≤ x.incomeForAllocation &&
      a.nolThroughDate ≤ x.changeYearNetLoss) &&
    x.disallowedBuiltInCapital+x.disallowedBuiltInOrdinary ≤ actualRBIL x

def measuredLimitation (x : LossLimitFacts) : Reorg.LimitYear :=
  let c := x.company
  let owner := c.owners
  let loss := lossCorporateStatus x false || x.excessCreditsOrCapital383
  let shift := (hasOwnerShift owner || hasEquityShift owner) && afterDays382 x > 0
  let treasury := c.treasury.any (AnnualTaxLaw.exceptRescue false)
  ⟨loss && shift,shiftsAtTest owner,reviewedEquity c,Reorg.exemptRate (stockDate c).month,
   (priorAllocation382 x).incomeThroughDate,afterDays382 x,divisor382 x,
   x.unabsorbedOrdinary,x.unabsorbedSpecial,actualRBIG x+actual338Gain x,!c.continuedTwoYears,
   exemptInCourt c,secondInCourt c,treasury,!operatingLossCompany x && !x.excessCreditsOrCapital383⟩
def appliedRestriction (x : LossLimitFacts) (state : Bool) : Option (Option Nat) := do
  guard (validLimitFacts x)
  let r ← AnnualTaxLaw.reducedNOL state (measuredLimitation x)
  return r.1

def changeCompany (buy : Nat) : CompanyChange :=
  {owners := stockChangeExample buy, continuedTwoYears := true,
   valuation := {stockIncludingPreferred := 3650000, valuesAfterSubsidiaryAndRegulatoryAdjustments := true}}
def restrictedVintage (buy : Nat) : LossLimitFacts :=
  {company := changeCompany buy,measured := EnterpriseLaw.calendar25,
   recognition := {methodAndNonrecognitionAdjustmentsVerified := true},
   incomeForAllocation := 365000, priorOperatingLoss := 300000,
   attributesRegulatoryAdjustmentsAndCourtInterestRecomputationConfirmed := true}
def treasuryReorganization : CompanyChange :=
  let x := changeCompany 500001
  let parties := [⟨some 1,0,[1000000,499999],.ordinary,none⟩,⟨some 2,0,[0,300000],.ordinary,none⟩,
    ⟨some 3,0,[0,200001],.ordinary,none⟩]
  {x with owners := {x.owners with ownership := parties},treasury := some ⟨true,true,499999,499999⟩}
theorem short_period_changes_denominator :
    let x := restrictedVintage 500001
    let short := {x with measured := ⟨⟨2025,1,1⟩,⟨2025,7,1⟩⟩}
    appliedRestriction short false = some (some 361) ∧
    (priorAllocation382 x).incomeThroughDate = 181000 ∧
    appliedRestriction x false = some (some 66424) :=
  by decide +kernel
theorem california_exceptions_go_both_ways :
    let x := restrictedVintage 500001
    let rescue := {x with company := treasuryReorganization}
    let interest := {x with priorOperatingLoss := 0,disallowedInterest := 50000}
    appliedRestriction rescue false = some none ∧ appliedRestriction rescue true = some (some 66424) ∧
    appliedRestriction interest false = some (some 66424) ∧ appliedRestriction interest true = some none :=
  by decide +kernel
theorem special_increase_after_termination :
    let x := restrictedVintage 500001
    let failed := {x with company := {x.company with continuedTwoYears := false}}
    appliedRestriction {failed with recognition := deemedPurchase 850000} false = some (some 150000) ∧
    appliedRestriction failed false = some (some 0) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
