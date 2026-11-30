import TaxLaw.StudioAndAthleticFilming
import TaxLaw.CertifiedScreenAmount
import TaxLaw.RefundableProductionYear
import TaxLaw.ProductionCarryYears

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

inductive ScreenFormat where
  | feature | televisionMovie | limitedSeries | series | relocated | independent
  | pilot | animatedFilm | competition
  deriving Repr, ToJson, FromJson, DecidableEq

structure FormatTest where
  format : ScreenFormat
  episodes : Nat
  shortestMinutes : Nat
  allMinutes : Nat
  producedHere : Bool
  licensedForBasicCable : Bool
  secondCaliforniaSeasonWithDeniedFirstAfterJune2025 : Bool
  editingAndPostSoundHereBP : Nat
  priorAnnualAward : Nat
  yearsSinceInitialAllocation : Nat
  monthsSincePriorPhotography : Nat
  deriving Repr, ToJson, FromJson

/-- Disjoint qualifying and excluded payments during the production period.
    Vendor visual effects are a subset of the charges. -/
structure ScreenCosts where
  withheld : Nat
  pension : Nat
  accidentHealth : Nat
  lifeDisability : Nat
  qualifyingLoanOut : Nat
  contractor : Nat
  excludedFamily : Nat
  excludedFivePercentOwners : Nat
  reuseLicensingAndResiduals : Nat
  development : Nat
  marketing : Nat
  excludedCreativeTalent : Nat
  excludedTrainees : Nat
  qualifiedCaliforniaPropertyAndServices : Nat
  thirdPartyCaliforniaVisual : Nat
  deriving Repr, ToJson, FromJson

def deductibleCrewBenefits (c : ScreenCosts) := c.pension+c.accidentHealth+c.lifeDisability
def includedScreenWages (c : ScreenCosts) :=
  c.withheld+deductibleCrewBenefits c+c.qualifyingLoanOut+c.contractor

def grossScreenWages (c : ScreenCosts) :=
  includedScreenWages c+c.excludedFamily+c.excludedFivePercentOwners+c.reuseLicensingAndResiduals+
    c.development+c.marketing+c.excludedCreativeTalent+c.excludedTrainees

structure ScreenApplication where
  estimatedJobsWagesIncludingAllowedVendorAdjustment : Nat
  estimatedCreditBeforeUplifts : Nat
  projectedPhotographyDays : Nat
  commissionEconomicBonusBP : Nat
  reasonableCauseFound : Bool
  suppliesRequiredDataIncludingRegistration : Bool
  careerReadinessComplete : Bool
  trainingFeePaid : Bool
  trainingFeeAnnualIncreases : Nat
  supplementedCrewWithTrainees : Nat
  trainingUpliftBP : Nat
  workplanChecklist : Bool
  submittedPlanWithinThirtyDaysAndBothAssessments : Bool
  safetyEvaluationVerified : Bool
  successorAfterExhaustionOrSixthYear : Bool
  recurringStudioCompliedWithPriorWorkplan : Bool
  deriving Repr, ToJson, FromJson

structure FilmRound where
  fiscalYear : Nat
  priorUnused : Nat
  independentUnusedWithinPrior : Nat
  discontinuedAward : Nat
  unclaimedDifference : Nat
  reducedForJobs : Nat
  inheritedUnused : Nat
  priorBorrowFromFinalYear : Nat
  availableAfterRegularRounds : Bool
  firstProgramExcessDemand : Nat
  deriving Repr, ToJson, FromJson

inductive ScreenOwner where
  | sole | sEntity | ownerShare | affiliatedBuyer | unrelatedBuyer
  deriving Repr, ToJson, FromJson, DecidableEq

structure LightAndCamera where
  project : ScreenGrant
  screen : FormatTest
  ledger : ScreenCosts
  application : ScreenApplication
  grantRound : FilmRound
  stage : Option StudioSeason
  certificateYear : Nat
  certificateDate : California.Date
  owner : ScreenOwner
  shareBP : Nat
  sold : Option Sale
  assigned : Nat
  affiliateTestAndReportingMet : Bool
  protectedLLC : Option SingleLLC
  alreadyUsed : Nat
  creditYear : Nat
  taxLiability : Nat
  currentRoom : Nat
  participants : List FourthParticipation
  participatingAffiliates : List FourthParticipation
  election : Option RefundVote
  priorFormRefundTerms : Bool
  annualBusinessCreditRoomCents : Nat
  arrearsCents : Nat
  deriving Repr, ToJson, FromJson

def expandedScreen (p : Program) (x : LightAndCamera) :=
  p == .fourth || (p == .third && x.stage.any (·.request.yearBeginning ≥ 2025))

def screenExpenseCeiling (p : Program) (x : LightAndCamera) :=
  let independent := x.project.charges.typeOfWork == .independent
  let r := if expandedScreen p x && !independent then Program.fourth else p
  projectCap r x.project.charges.typeOfWork

def kindOfProduction (p : Program) (x : LightAndCamera) : Bool :=
  let r := x.screen
  let c := x.project.category
  let k := c.kind
  let standard := k == .feature
  let amount := c.budgetPerFeatureOrEpisode
  let full := standard && r.producedHere && amount ≥ 1000000
  let old := p == .first || p == .second
  let modern := expandedScreen p x
  match r.format with
  | .feature => standard && typeQualified p c
  | .televisionMovie => old && standard && amount ≥ 500000
  | .limitedSeries =>
    if old then standard && amount ≥ 500000
    else full && r.episodes ≥ 2 && r.shortestMinutes > 40
  | .series =>
    full && r.episodes > 0 &&
      if modern then r.allMinutes ≥ 20*r.episodes
      else if p == .first then r.licensedForBasicCable else r.shortestMinutes > 40
  | .pilot => full && p != .first && (if modern then r.shortestMinutes ≥ 20 else r.shortestMinutes > 40)
  | .independent => k == .independent && typeQualified (if modern then .fourth else p) c
  | .relocated => (k == .firstRelocation || k == .laterRelocation) && typeQualified p c
  | .animatedFilm | .competition => modern && full

def filmYearInRound (p : Program) (y : Nat) : Bool :=
  match p with
  | .first => 2009 ≤ y && y < 2017 | .second => 2015 ≤ y && y < 2020
  | .third => 2020 ≤ y && y < 2025 | .fourth => 2025 ≤ y && y < 2030

def studioOrRound (p : Program) (x : LightAndCamera) :=
  let y := x.grantRound.fiscalYear
  if x.stage.isSome then p == .third && 2021 ≤ y
  else filmYearInRound p y ||
    (x.grantRound.availableAfterRegularRounds && ((p == .third && y ≥ 2025) || (p == .fourth && y ≥ 2030)))

def shootingTerms (p : Program) (x : LightAndCamera) : Bool :=
  let s := x.project.schedule
  let a := x.application
  let overrideFirst := p == .fourth && x.screen.secondCaliforniaSeasonWithDeniedFirstAfterJune2025
  let permitted := filmingSchedule p {s with earlierSeasonWouldBar := s.earlierSeasonWouldBar && !overrideFirst}
  permitted.2 &&
    (p != .fourth || (a.workplanChecklist && a.safetyEvaluationVerified &&
       (!a.successorAfterExhaustionOrSixthYear || x.screen.editingAndPostSoundHereBP ≥ 7500)))

def completeScreenCosts (p : Program) (x : LightAndCamera) : Bool :=
  let g := x.project
  let a := x.application
  let c := g.charges
  let visual := c.qualifiedVisual
  let y := x.ledger
  let costs := includedScreenWages y+y.qualifiedCaliforniaPropertyAndServices
  launch p ≤ x.certificateYear && x.grantRound.fiscalYear ≤ x.certificateDate.year &&
  x.certificateDate.valid && x.certificateYear ≤ x.certificateDate.year &&
  x.certificateDate.year ≤ x.certificateYear+1 &&
  (p == .first || x.certificateDate.stamp ≥ launch p*10000+701) &&
  studioOrRound p x && kindOfProduction p x && shootingTerms p x &&
  a.suppliesRequiredDataIncludingRegistration && (p == .first || a.careerReadinessComplete) &&
  ((p != .third && p != .fourth) || a.trainingFeePaid) &&
  stateEligible c && c.typeOfWork == g.category.kind && c.budgetHereBP == g.schedule.costsHereBP &&
  c.daysHereBP == g.schedule.daysHereBP && (p != .fourth || x.screen.editingAndPostSoundHereBP ≤ 10000) &&
  c.qualified == costs && costs ≤ g.schedule.budgetWithQualifiedExpenditures &&
  c.remoteOriginal+c.localResidentRemoteWages+visual+c.musicInState ≤ min costs (screenExpenseCeiling p x) &&
  y.thirdPartyCaliforniaVisual ≤ costs && visual ≤ g.allVisualCosts &&
  (visual == 0 || visual ≥ 10000000 || 4*visual ≥ 3*g.allVisualCosts)
end TaxLaw.CorporateEarningsLaw
