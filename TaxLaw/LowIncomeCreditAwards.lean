import TaxLaw.BuildingAcquisitionBasis

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

/-- Form 8610 Part II, 2025. State totals include home rule cities. -/
structure HousingBudget where
  statePopulation : Nat
  previousUnused : Nat
  returnedFromPriorYears : Nat
  requestedNational : Option Date
  allQualifiedStatesPopulation : Nat
  nationalPool : Nat
  awardedStatewide : Nat
  awardedToQualifiedNonprofits : Nat
  homeRulePopulations : List Nat := []
  deriving Repr, ToJson, FromJson

def qualifyNational (s : HousingBudget) :=
  s.previousUnused == 0 && s.statePopulation > 0 && s.statePopulation ≤ s.allQualifiedStatesPopulation &&
  s.requestedNational.any (fun d => d.valid && d.year == 2025 && d.stamp ≤ 20250501)
def nationalToState (s : HousingBudget) :=
  if qualifyNational s then DRD.ratio s.statePopulation s.allQualifiedStatesPopulation s.nationalPool else 0
def indexedStateBase (population : Nat) := max 3455000 (3*population)
def sources2025 (s : HousingBudget) :=
  indexedStateBase s.statePopulation + s.returnedFromPriorYears + nationalToState s
def housingCeiling (s : HousingBudget) := sources2025 s + s.previousUnused
def nextStateCarry (s : HousingBudget) := sources2025 s - (s.awardedStatewide-s.previousUnused)
def assignedToPool (s : HousingBudget) := s.previousUnused-s.awardedStatewide
def homeRuleAward (s : HousingBudget) (city : Nat) := DRD.ratio city s.statePopulation (housingCeiling s)
def otherHousingAgencies (s : HousingBudget) :=
  housingCeiling s - (s.homeRulePopulations.map (homeRuleAward s)).sum
def nonprofitReservation (s : HousingBudget) : Bool :=
  10*(s.awardedStatewide-s.awardedToQualifiedNonprofits) ≤ 9*housingCeiling s
def budgetVerified (s : HousingBudget) :=
  s.statePopulation > 0 && s.homeRulePopulations.sum ≤ s.statePopulation &&
  s.awardedToQualifiedNonprofits ≤ s.awardedStatewide && s.awardedStatewide ≤ housingCeiling s &&
  nonprofitReservation s

theorem older_ceiling_spent_first (s : HousingBudget) (ok : s.awardedStatewide ≤ housingCeiling s) :
    s.awardedStatewide + assignedToPool s + nextStateCarry s = housingCeiling s := by
  simp only [assignedToPool,nextStateCarry,housingCeiling] at *
  omega

/-- Award order implicit in the amount previously charged to this
    agency for the same year. Agency caps trim newest awards first. -/
inductive HousingAwardType where
  | onService
  | laterBinding (commitment : Date)
  | additional (latestPriorBasis newBasis statutoryAdditionalLimit : Nat)
  | carryover (basisAfterOneYear expectedBySecondClose : Nat)
      (rehabInRequiredYear : Bool)
  | projectWide (startYear endYear : Nat) (specified : Date)
  deriving Repr, ToJson, FromJson

structure HousingAward where
  method : HousingAwardType
  allocatedIn : Nat
  appliesFrom : Nat
  face : Nat
  agencyCeiling : Nat
  earlierAllocations : Nat
  deriving Repr, ToJson, FromJson

def agencyCharge (q : HousingAward) := min q.face (q.agencyCeiling-q.earlierAllocations)
def qualifiesCarryover (year placed actual expected : Nat) :=
  year ≤ placed && placed ≤ year + 2 && expected > 0 && 10*actual > expected

def thisHousingAward (q : HousingAward) (placed during : Nat) (existing : Bool) :=
  let cap := agencyCharge q
  if q.appliesFrom > during || q.allocatedIn > q.appliesFrom then 0 else
  match q.method with
  | .onService => if q.allocatedIn == placed then cap else 0
  | .laterBinding c => if c.valid && c.year ≤ placed && placed < q.appliesFrom then cap else 0
  | .additional prior basis limit => if basis > prior then min cap limit else 0
  | .carryover actual expected rehab =>
    if qualifiesCarryover q.allocatedIn placed actual expected && (!existing || rehab) then cap else 0
  | .projectWide first last specified =>
    if first ≤ q.allocatedIn && q.allocatedIn ≤ placed && placed ≤ last &&
      specified.valid && specified.year ≤ placed then cap else 0

inductive QAPCriterion where
  | location | housingNeeds | development | sponsor | specialNeeds | waitingList
  | families | eventualOwnership | energyEfficiency | historicNature
  deriving DecidableEq, Repr, ToJson, FromJson

def allocationCriteria : List QAPCriterion :=
  [.location,.housingNeeds,.development,.sponsor,.specialNeeds,.waitingList,
   .families,.eventualOwnership,.energyEfficiency,.historicNature]

structure AgencyDiligence where
  sameJurisdictionAndApprovedPlan : Bool
  criteria : List QAPCriterion
  preferencesAndComplianceMonitoring : Bool
  localCommentsMarketStudyAndPublicReasons : Bool
  feasibilityAllThreeDatesAndSubsidyCertification : Bool
  deriving Repr, ToJson, FromJson

def allocationPlanOK (a : AgencyDiligence) :=
  a.sameJurisdictionAndApprovedPlan && allocationCriteria.all (a.criteria.contains ·) &&
  a.preferencesAndComplianceMonitoring && a.localCommentsMarketStudyAndPublicReasons &&
  a.feasibilityAllThreeDatesAndSubsidyCertification

structure NonprofitSponsor where
  exempt501c3Or4 : Bool
  agencyFindsIndependent : Bool
  promotesLowIncomeHousing : Bool
  ownsAndMateriallyParticipatesThroughout : Bool
  viaWhollyOwnedCorporation : Bool
  deriving Repr, ToJson, FromJson

def nonprofitQualified (s : NonprofitSponsor) :=
  s.exempt501c3Or4 && s.agencyFindsIndependent && s.promotesLowIncomeHousing &&
    s.ownsAndMateriallyParticipatesThroughout

structure CreditAgency where
  awards : List HousingAward
  allowablePercentage : Nat
  qualifiedBasisCap : Nat
  feasibleLimitAndAgreement : Nat
  inspections : AgencyDiligence
  post2020NonMinimal : Bool
  nonprofit : Option NonprofitSponsor := none
  stateBudget2025 : Option HousingBudget := none
  deriving Repr, ToJson, FromJson

def allocationThrough (a : CreditAgency) (placed during : Nat) (existing : Bool) :=
  if allocationPlanOK a.inspections then
    min a.feasibleLimitAndAgreement ((a.awards.map (fun x => thisHousingAward x placed during existing)).sum)
  else 0

theorem strict_ten_percent :
    qualifiesCarryover 2023 2025 50000 500000 = false ∧
    qualifiesCarryover 2023 2025 50001 500000 = true ∧
    qualifiesCarryover 2022 2025 50001 500000 = false ∧
    indexedStateBase 1151666 = 3455000 ∧ indexedStateBase 1151667 = 3455001 := by decide +kernel

/-- Qualified contract and optional refusal right have distinct price
    floors. Contribution and distribution amounts are already net of
    duplications. The index reflects the 5% annual limit in §42(h)(6)(G). -/
structure ProjectSaleOffer where
  enforceableAndContinuingUse : Bool
  unrestrictedFairValue : Nat
  offeredUnrestricted : Nat
  debt : Nat
  obligatedInvestorCashInBasis : Nat
  inflationAdjustmentBP : Nat
  otherCapital : Nat
  projectedCashDistributions : Nat
  offeredRestricted : Nat
  firstRefusalEligibleHolder : Bool
  securedPrincipalOutsideFiveYears : Nat
  taxesOnSale : Nat
  refusalPrice : Nat
  deriving Repr, ToJson, FromJson

def adjustedInvestorCash (x : ProjectSaleOffer) :=
  x.obligatedInvestorCashInBasis + DRD.ratio x.inflationAdjustmentBP 10000 x.obligatedInvestorCashInBasis
def fundedProjectPrice (x : ProjectSaleOffer) :=
  x.debt + adjustedInvestorCash x + x.otherCapital
def minimumContract (bp : Nat) (x : ProjectSaleOffer) :=
  (bp*(fundedProjectPrice x-x.projectedCashDistributions)+9999)/10000
def acceptableContract (bp : Nat) (x : ProjectSaleOffer) :=
  x.enforceableAndContinuingUse && x.offeredUnrestricted == x.unrestrictedFairValue &&
    x.offeredRestricted ≥ minimumContract bp x
def refusalMinimum (x : ProjectSaleOffer) := x.securedPrincipalOutsideFiveYears+x.taxesOnSale

structure ExtendedCommitment where
  qualifiedRecordedCovenantInEffect : Bool
  agreedFraction : Nat
  starts : Date
  agreedEnd : Date
  determinationAndCorrection : Option (Date × Date) := none
  eligibleForeclosure : Option Date := none
  writtenRequest : Option Date := none
  stricterContractOrStateRule : Bool := false
  noQualifiedContractWithinYear : Bool := false
  offer : Option ProjectSaleOffer := none
  deriving Repr, ToJson, FromJson

def scheduledCommitmentEnd (q : ExtendedCommitment) (firstYear : Nat) : Date :=
  let floor : Date := ⟨firstYear+29,12,31⟩
  if q.agreedEnd.stamp > floor.stamp then q.agreedEnd else floor

def failedContractProcess (q : ExtendedCommitment) (firstYear : Nat) :=
  q.noQualifiedContractWithinYear && !q.stricterContractOrStateRule &&
    q.writtenRequest.any (fun d => d.valid && firstYear+14 ≤ d.year) &&
    !q.offer.any (acceptableContract q.agreedFraction)

def agreementCured (q : ExtendedCommitment) (year : Nat) :=
  q.determinationAndCorrection.any (fun (d,fixed) =>
    d.year == year && d.valid && fixed.valid && d.stamp ≤ fixed.stamp &&
      (ISO.afterMonths d 12).valid && fixed.stamp ≤ (ISO.afterMonths d 12).stamp)

def continuingCommitment (q : ExtendedCommitment) (firstYear year : Nat) :=
  let yearEnd : Date := ⟨year,12,31⟩
  q.starts.valid && q.starts.year == firstYear && q.agreedEnd.valid &&
    yearEnd.stamp ≤ (scheduledCommitmentEnd q firstYear).stamp &&
    (q.qualifiedRecordedCovenantInEffect || agreementCured q year) &&
    q.eligibleForeclosure.all (fun d => d.valid && yearEnd.stamp < d.stamp) &&
    !(failedContractProcess q firstYear &&
      q.writtenRequest.any (fun d => (ISO.afterMonths d 12).stamp ≤ yearEnd.stamp))

end TaxLaw.BusinessCreditsLaw
