import TaxLaw.LowIncomeCreditAwards

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)
open Incentives (Occupancy)

/-- One building. The original schedule follows the property on a
    §42(d)(7) acquisition. Whole-year owners use 365 days. Partial
    interests require certified days after the Form 8609-A allocation
    rule for the transfer month. -/
structure HousingInterest where
  successorPurchased : Option Date := none
  qualifyingDays : Nat := 365
  portionBP : Nat := 10000
  estateOrTrust : Bool := false
  deriving Repr, ToJson, FromJson

structure BasisExpansion where
  precedingQualified : Nat
  greatestPriorQualified : Nat
  /-- Monthly closing occupancy in the expansion year. -/
  months : List Occupancy
  deriving Repr, ToJson, FromJson

structure HousingAdministration where
  eligible1986AndContinuingProject : Bool
  firstYearCertificateOrException : Bool
  timelyAnnualReturn : Bool
  timelyAnnualAgencyReport : Bool
  incomeRecertificationWaiver : Bool := false
  identifiedMultibuildingProjectVerified : Bool := false
  /-- Latest service under §42(g)(3)(B), after election for
      additional buildings and independent verification of the window. -/
  deemedService : Option Date := none
  deriving Repr, ToJson, FromJson

/-- Full calendar year ending December 31, 2025. Monetary amounts
    in dollars. Verify any historical COVID relief, Form 8609 maxima,
    applicable month rates and §49 adjustments for this property. -/
structure AffordableProperty where
  service : Date
  nextYearElection : Bool := false
  buildings : HousingConstruction
  bonds : HousingBonds := {}
  election : Option HousingRateMonth := none
  publishedApplicableBP : Nat
  agency : CreditAgency
  extended : ExtendedCommitment
  policy : ProjectTenancy
  firstClose : BuildingRoster
  fullMonthsAtFirst : List Occupancy
  laterClose : Option BuildingRoster := none
  growthHistory : Option BasisExpansion := none
  /-- Reconciled first-year deferred amount for the entire building if
      the agency limits, applicable percentage or rules have changed. -/
  deferredOverride : Option Nat := none
  holding : HousingInterest := {}
  administration : HousingAdministration
  amountsAndElectionsVerified : Bool
  deriving Repr, ToJson, FromJson

def startHousingPeriod (x : AffordableProperty) :=
  let service := x.administration.deemedService.getD x.service
  let year := service.year + (if x.nextYearElection then 1 else 0)
  max year (((housingPurchase x.buildings.category).map (·.rehabilitationCreditYear)).getD year)

def housingPeriod (x : AffordableProperty) := 2026 - startHousingPeriod x
def currentRoster (x : AffordableProperty) := x.laterClose.getD x.firstClose
def closeFraction (x : AffordableProperty) (r : BuildingRoster) :=
  housingFraction x.policy (unitMeasures x.policy r.units)
def openingFraction (x : AffordableProperty) :=
  DRD.ratio 1 12 (x.fullMonthsAtFirst.map (housingFraction x.policy)).sum
def approvedPercentage (x : AffordableProperty) :=
  min x.agency.allowablePercentage (max x.publishedApplicableBP
    (percentageFloor x.buildings x.bonds x.service x.agency.post2020NonMinimal))
def basisOn (x : AffordableProperty) (bp : Nat) :=
  min x.agency.qualifiedBasisCap (projectQualifiedBasis x.policy x.buildings x.bonds bp)
def basisAtClose (x : AffordableProperty) (r : BuildingRoster) :=
  basisOn x (closeFraction x r)

def originalBuildingOK (x : AffordableProperty) :=
  match x.buildings.category with
  | .newProperty => true
  | .existing purchase => qualifiesAcquisition purchase (startHousingPeriod x)
  | .separateRehabilitation r =>
    let endDate := ISO.afterMonths r.periodStarts 24
    let actual := projectQualifiedBasis x.policy x.buildings x.bonds (closeFraction x x.firstClose)
    r.periodStarts.valid && endDate.valid && (California.Statute.plusDays 1 x.service).stamp == endDate.stamp &&
      enoughRehabilitation r x.service actual (restrictedUnits x.policy x.firstClose.units).length false

def projectComplies (x : AffordableProperty) :=
  x.administration.eligible1986AndContinuingProject && originalBuildingOK x &&
    projectPasses x.policy x.firstClose && projectPasses x.policy (currentRoster x)

def yearComplies (x : AffordableProperty) :=
  projectComplies x && allocationPlanOK x.agency.inspections &&
  x.administration.firstYearCertificateOrException &&
  continuingCommitment x.extended (startHousingPeriod x) 2025

def neededOpeningMonths (x : AffordableProperty) :=
  if x.service.year < startHousingPeriod x then 12 else
  (if x.service.day == 1 then 13 else 12)-x.service.month

def housingMeasured (x : AffordableProperty) :=
  let c := x.buildings
  let b := x.bonds
  let a := x.administration
  let r := currentRoster x
  x.amountsAndElectionsVerified && x.service.valid && x.service.year ≤ 2025 &&
    1 ≤ housingPeriod x && housingPeriod x ≤ 15 &&
    rosterMeasured x.firstClose && rosterMeasured r &&
    (!x.policy.publicOrNonprofitActionPlan || (x.policy.ownerOrRelatedResides &&
      x.firstClose.units.length ≤ 4 && r.units.length ≤ 4)) &&
    (x.firstClose.otherResidentialUnits+r.otherResidentialUnits == 0 || a.identifiedMultibuildingProjectVerified) &&
    a.deemedService.all (fun d => d.valid && x.service.stamp ≤ d.stamp && d.year ≤ 2025 &&
      a.identifiedMultibuildingProjectVerified) &&
    x.fullMonthsAtFirst.length == neededOpeningMonths x &&
    x.fullMonthsAtFirst.all Incentives.measured && openingFraction x ≤ closeFraction x x.firstClose &&
    (housingPeriod x != 1 || (x.laterClose.isNone && c.postFirstYearGrantCosts == 0)) &&
    x.holding.qualifyingDays ≤ 365 && x.holding.portionBP ≤ 10000 &&
    x.holding.successorPurchased.all (fun d => d.valid && startHousingPeriod x ≤ d.year && d.year ≤ 2025) &&
    b.volumeCapBondBasis ≤ b.landAndBuilding && b.eligibleFinanced ≤ b.volumeCapBondBasis &&
    b.eligibleFinanced ≤ unboostedHousing c b &&
    (!x.policy.ruralNonmetroFloor || !anyBondRelief b) &&
    housingRemovals c b ≤ c.firstCloseResidential+c.commonFacilities+facilityBasis c &&
    c.postFirstYearGrantCosts ≤ unboostedHousing c b &&
    x.extended.agreedFraction ≤ 10000 && x.election.all (earlierRateElection · b) &&
    x.agency.stateBudget2025.all budgetVerified &&
    0 < approvedPercentage x && approvedPercentage x ≤ 10000

/-- §42(h)(1), (4), (6) and (7). Below 50%, exempt only credit
    attributable to financed eligible basis. The 2026 alternative
    minimum does not apply to a 2025 placement. -/
def awardLimit (x : AffordableProperty) (year gross : Nat) :=
  let a := x.agency
  let b := x.bonds
  let issued := allocationThrough a x.service.year year (housingPurchase x.buildings.category).isSome
  let bond := if halfFinanced b then gross else if exemptAllocation b then
      DRD.ratio b.eligibleFinanced (unboostedHousing x.buildings b) gross else 0
  min a.feasibleLimitAndAgreement (issued+bond)

def priceHousing (x : AffordableProperty) (basis : Nat) :=
  DRD.ratio (approvedPercentage x) 10000 basis
def capProportion (cap full computed : Nat) :=
  if full ≤ cap then computed else DRD.ratio cap full computed

def firstPrice (x : AffordableProperty) :=
  let full := priceHousing x (basisAtClose x x.firstClose)
  let cap := awardLimit x (startHousingPeriod x) full
  let amount := priceHousing x (basisOn x (openingFraction x))
  min cap (capProportion cap full amount)
def deferredHousing (x : AffordableProperty) :=
  let full := priceHousing x (basisAtClose x x.firstClose)
  x.deferredOverride.getD (min full (awardLimit x (startHousingPeriod x) full)-firstPrice x)

/-- Form 8609-A, line 11. Recovered increases already reached in a
    prior year receive the full two-thirds share. New highs require
    an additional first-year monthly adjustment. -/
def additionalHousing (x : AffordableProperty) (original newBasis : Nat) : Option Nat := do
  if newBasis ≤ original then return 0
  let g ← x.growthHistory
  guard (g.precedingQualified ≤ g.greatestPriorQualified && original ≤ g.greatestPriorQualified)
  if newBasis ≤ g.greatestPriorQualified then return newBasis-original
  guard (g.months.length == 12 && g.months.all Incentives.measured)
  let prior := max original g.precedingQualified
  let monthly := g.months.map (fun m => basisOn x (housingFraction x.policy m) - prior)
  return min (newBasis-original) (prior-original+DRD.ratio 1 12 monthly.sum)

structure HousingCurrent where
  complianceYear : Nat
  initialQualified : Nat
  closingQualified : Nat
  adjustedAddedBasis : Nat
  taxesDeferredToEleven : Nat
  allocationLimit : Nat
  buildingCredit : Nat
  taxpayerCredit : Nat
  deriving Repr, DecidableEq, ToJson

def creditForPeriod (x : AffordableProperty) : Option HousingCurrent := do
  guard (housingMeasured x)
  let n := housingPeriod x
  let original := basisAtClose x x.firstClose
  let current := if projectComplies x then basisAtClose x (currentRoster x) else 0
  let deferred := deferredHousing x
  let extra ← additionalHousing x original current
  let full := priceHousing x (if n ≤ 10 then current else current-original)
  let cap := awardLimit x 2025 full
  let normal := if n ≤ 10 then min original current else 0
  let potential := DRD.ratio (approvedPercentage x) 30000 (3*normal+2*extra)
  let grant := x.buildings.postFirstYearGrantCosts
  let loss := DRD.ratio grant (unboostedHousing x.buildings x.bonds) potential
  let regular := min cap (capProportion cap full (potential-loss))
  let makeup := if n == 11 then deferred else 0
  let annualCap := if n == 11 then awardLimit x 2025 (priceHousing x (max current original)) else cap
  let earned :=
    if !yearComplies x then 0
    else if n == 1 then firstPrice x
    else min annualCap (regular+makeup)
  let owner := DRD.ratio (x.holding.qualifyingDays*x.holding.portionBP) 3650000 earned
  return ⟨n,original,current,extra,deferred,annualCap,earned,owner⟩

def tenantsHere (low : Nat) : BuildingRoster :=
  let apartment := testApartment 45000
  let market := {testApartment 80000 with initiallyQualified := false}
  {units := List.replicate low apartment ++ List.replicate (12-low) market}

def fundedHomes (year allocation : Nat) : AffordableProperty :=
  let s : Date := ⟨year,10,1⟩
  let a : CreditAgency :=
    {awards := [⟨.onService,year,year,allocation,3000000,1200000⟩],
     allowablePercentage := 900,qualifiedBasisCap := 1000000,feasibleLimitAndAgreement := 90000,
     inspections := ⟨true,allocationCriteria,true,true,true⟩,post2020NonMinimal := year > 2020}
  let tenants := tenantsHere 6
  {service := s,buildings := {category := .newProperty,firstCloseResidential := 1000000},
   publishedApplicableBP := 900,agency := a,policy := sixtyProject,
   extended := {qualifiedRecordedCovenantInEffect := true,agreedFraction := 5000,
                starts := s,agreedEnd := ⟨year+29,12,31⟩},
   firstClose := tenants,fullMonthsAtFirst := List.replicate 3 (unitMeasures sixtyProject tenants.units),
   administration := {eligible1986AndContinuingProject := true,firstYearCertificateOrException := true,
                      timelyAnnualReturn := true,timelyAnnualAgencyReport := true},
   amountsAndElectionsVerified := true}

def gainedUnits (year : Nat) : AffordableProperty :=
  let q := fundedHomes year 67500
  let months := List.replicate 9 (unitMeasures sixtyProject (tenantsHere 6).units) ++
    List.replicate 3 (unitMeasures sixtyProject (tenantsHere 9).units)
  {q with laterClose := some (tenantsHere 9),growthHistory := some ⟨500000,500000,months⟩}

def annualDwellingCredit (x : AffordableProperty) := (creditForPeriod x).map (·.taxpayerCredit)

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem follows_initial_incentive :
    annualDwellingCredit (fundedHomes 2025 45000) = some (Incentives.firstSteps (Incentives.homes 1).building) ∧
    annualDwellingCredit (fundedHomes 2015 45000) = some (Incentives.firstSteps (Incentives.homes 11).building) ∧
    annualDwellingCredit (fundedHomes 2025 30000) = some 7500 := by decide +kernel

theorem credit_growth_after_ten :
    annualDwellingCredit (gainedUnits 2024) = some 48750 ∧
    annualDwellingCredit (gainedUnits 2015) = some 37500 ∧
    annualDwellingCredit (gainedUnits 2011) = some 3750 ∧
    annualDwellingCredit (gainedUnits 2010) = none := by decide +kernel

end TaxLaw.BusinessCreditsLaw
