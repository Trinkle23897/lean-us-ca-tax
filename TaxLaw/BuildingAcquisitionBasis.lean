import TaxLaw.LowIncomeUnitTests

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

/-- Each ignored placement is certified under §42(d)(2)(D)(i), including
    the earlier ten-year test for a government, nonprofit or foreclosing creditor. -/
inductive EarlierHousingUse where
  | ordinary | transferredBasis | inherited | publicTaxExempt
  | purchaseMoneyForeclosureResoldWithinYear | singleFamilyPrincipal
  deriving Repr, DecidableEq, ToJson, FromJson

structure HousingAcquisition where
  purchased179 : Bool
  bought : Date
  priorUses : List (EarlierHousingUse × Date)
  previousRelatedUse : Bool
  federallyAssisted : Bool
  stateAssisted : Bool
  bankFailureWaiver : Bool
  rehabilitationCreditYear : Nat
  regularRehabilitationQualified : Bool
  /-- Qualification after relaxing the 20% and per-unit tests. Only
      applies to acquisition credit with a §42(d)(6)(B) waiver. -/
  rehabilitationAtTwoThirdsQualified : Bool
  deriving Repr, ToJson, FromJson

def elapsedTen (x : HousingAcquisition) :=
  x.priorUses.all (fun (kind,d) => kind != .ordinary ||
    ((ISO.afterMonths d 120).valid && (ISO.afterMonths d 120).stamp ≤ x.bought.stamp))

def assistedTenYearWaiver (x : HousingAcquisition) :=
  x.federallyAssisted || x.stateAssisted || x.bankFailureWaiver

def waivedAcquisitionRehab (x : HousingAcquisition) :=
  x.bankFailureWaiver && x.rehabilitationAtTwoThirdsQualified

def qualifiesAcquisition (x : HousingAcquisition) (firstYear : Nat) :=
  x.purchased179 && !x.previousRelatedUse && x.bought.valid && x.bought.year ≤ firstYear &&
  x.priorUses.all (fun (_,d) => d.valid && d.stamp ≤ x.bought.stamp) &&
  (assistedTenYearWaiver x || elapsedTen x) &&
  (x.regularRehabilitationQualified || waivedAcquisitionRehab x) &&
  x.rehabilitationCreditYear ≤ firstYear

structure PremiumDwelling where
  adjustedBasis : Nat
  cost : Nat
  costAtAverageLowIncomeQuality : Nat
  excludeOnlyPremium : Bool
  deriving Repr, ToJson, FromJson

def premiumExcess (p : PremiumDwelling) := p.cost - p.costAtAverageLowIncomeQuality
def smallExcess (p : PremiumDwelling) : Bool :=
  100*premiumExcess p ≤ 15*p.costAtAverageLowIncomeQuality
def removePremium (p : PremiumDwelling) :=
  if p.excludeOnlyPremium && smallExcess p then premiumExcess p else p.adjustedBasis

def facilityLimit (projectBasis : Nat) :=
  DRD.ratio 1 100 (25*(min 15000000 projectBasis) + 10*(projectBasis-15000000))

structure HousingRehabilitation where
  periodStarts : Date
  capitalExpenditures24Months : Nat
  adjustedBasisAtStart : Nat
  qualifiesLowIncomeBenefit : Bool
  governmentAcquisitionElection : Bool
  thresholdIfBefore2025 : Nat
  deriving Repr, ToJson, FromJson

def perUnitMinimum (placed : Date) (x : HousingRehabilitation) :=
  if placed.year == 2025 then 8500 else x.thresholdIfBefore2025

def enoughRehabilitation (x : HousingRehabilitation) (placed : Date)
    (qualified units : Nat) (relaxedAcquisition : Bool) :=
  x.qualifiesLowIncomeBenefit && units > 0 && perUnitMinimum placed x > 0 &&
  (relaxedAcquisition || x.governmentAcquisitionElection ||
    5*x.capitalExpenditures24Months ≥ x.adjustedBasisAtStart) &&
  3*qualified ≥ (if relaxedAcquisition then 2 else 3)*units*perUnitMinimum placed x

inductive HousingClass where
  | newProperty
  | existing (x : HousingAcquisition)
  | separateRehabilitation (x : HousingRehabilitation)
  deriving Repr, ToJson, FromJson

def housingPurchase : HousingClass → Option HousingAcquisition
  | .existing x => some x
  | _ => none
def housingWork : HousingClass → Option HousingRehabilitation
  | .separateRehabilitation x => some x
  | _ => none

/-- Certified basis components before the §42(d)(5) boost. For a
    succeeding owner, use the predecessor's first-year data. Base
    amounts reflect §49 and any §47 basis effect. -/
structure HousingConstruction where
  category : HousingClass
  firstCloseResidential : Nat
  commonFacilities : Nat := 0
  projectEligibleBasisForFacilities : Nat := 0
  communityFacilityFor60Percent : Nat := 0
  facilityAllowanceUsedElsewhere : Nat := 0
  otherPropertyBasisRolledIn : Nat := 0
  premiumUnits : List PremiumDwelling := []
  grantFirstYear : Nat := 0
  postFirstYearGrantCosts : Nat := 0
  censusTractDesignation : Bool := false
  difficultDevelopmentDesignation : Bool := false
  stateFeasibilityBoost : Bool := false
  transitionalServiceBasis : Nat := 0
  deriving Repr, ToJson, FromJson

/-- Outstanding or previously outstanding §103 debt. Enter eligible
    §146 bond amounts after testing redemption or refunding. Exclude
    identified construction financing redeemed before service and
    proceeds removed from the eligible basis by election. -/
structure HousingBonds where
  remaining103Financing : Bool := false
  constructionException : Bool := false
  excludeProceeds : Nat := 0
  landAndBuilding : Nat := 0
  volumeCapBondBasis : Nat := 0
  eligibleFinanced : Nat := 0
  issuerAndQualifiedPlan : Bool := false
  post2020NonMinimal : Bool := false
  deriving Repr, ToJson, FromJson

def exemptAllocation (b : HousingBonds) :=
  b.issuerAndQualifiedPlan && b.volumeCapBondBasis > 0
def halfFinanced (b : HousingBonds) :=
  exemptAllocation b && b.landAndBuilding > 0 && 2*b.volumeCapBondBasis ≥ b.landAndBuilding
def anyBondRelief (b : HousingBonds) :=
  halfFinanced b || (exemptAllocation b && b.eligibleFinanced > 0)

def facilityBasis (x : HousingConstruction) :=
  if x.censusTractDesignation then min x.communityFacilityFor60Percent
    (facilityLimit x.projectEligibleBasisForFacilities - x.facilityAllowanceUsedElsewhere) else 0
def housingBoost (x : HousingConstruction) (b : HousingBonds) :=
  (housingPurchase x.category).isNone &&
    (x.censusTractDesignation || x.difficultDevelopmentDesignation ||
      (x.stateFeasibilityBoost && !anyBondRelief b))
def housingRemovals (x : HousingConstruction) (b : HousingBonds) :=
  b.excludeProceeds + x.grantFirstYear + (x.premiumUnits.map removePremium).sum +
    if (housingPurchase x.category).isSome then x.otherPropertyBasisRolledIn else 0

def unboostedHousing (x : HousingConstruction) (b : HousingBonds) :=
  x.firstCloseResidential+x.commonFacilities+facilityBasis x-housingRemovals x b

def eligibleHousingBasis (x : HousingConstruction) (b : HousingBonds) :=
  DRD.ratio (if housingBoost x b then 130 else 100) 100 (unboostedHousing x b)
def servicesAdd (p : ProjectTenancy) (x : HousingConstruction) (qualified : Nat) :=
  if p.transitionalHomelessProject24Months then
    min x.transitionalServiceBasis (DRD.ratio 1 5 qualified) else 0

def projectQualifiedBasis (p : ProjectTenancy) (x : HousingConstruction) (b : HousingBonds)
    (fractionBasisPoints : Nat) :=
  let base := DRD.ratio fractionBasisPoints 10000 (eligibleHousingBasis x b)
  base + servicesAdd p x base

structure HousingRateMonth where
  earlierEvent : Date
  bindingAllocationAgreement : Bool
  bondIssue : Bool
  electedOn : Date
  deriving Repr, ToJson, FromJson

def earlierRateElection (e : HousingRateMonth) (b : HousingBonds) :=
  let next := ISO.afterMonths {e.earlierEvent with day := 5} 1
  (e.bindingAllocationAgreement || (e.bondIssue && halfFinanced b)) &&
    e.earlierEvent.valid && e.electedOn.valid && next.valid &&
    e.earlierEvent.stamp ≤ e.electedOn.stamp && e.electedOn.stamp ≤ next.stamp

def rateSelection (placed : Date) (earlier : Option HousingRateMonth) :=
  let selected :=  (earlier.map (·.earlierEvent)).getD placed
  if selected.stamp < placed.stamp then selected else placed

def presentValue70 (x : HousingConstruction) (b : HousingBonds) :=
  (housingPurchase x.category).isNone && !b.remaining103Financing &&
    !(housingWork x.category).any (·.governmentAcquisitionElection)

def percentageFloor (x : HousingConstruction) (b : HousingBonds) (placed : Date)
    (nonMinimalAllocationAfter2020 : Bool) :=
  if presentValue70 x b && placed.stamp > 20080730 then 900
  else if placed.year > 2020 && (nonMinimalAllocationAfter2020 || b.post2020NonMinimal) then 400
  else 0

def bondCoverage (financed : Nat) : HousingBonds :=
  {landAndBuilding := 1000000,volumeCapBondBasis := financed,eligibleFinanced := financed,
   issuerAndQualifiedPlan := true,remaining103Financing := true,post2020NonMinimal := true}

def housingRehab2025 : HousingRehabilitation :=
  ⟨⟨2024,1,1⟩,30000,150000,true,false,0⟩

theorem project_basis_boundaries :
    halfFinanced (bondCoverage 250000) = false ∧ halfFinanced (bondCoverage 499999) = false ∧
    halfFinanced (bondCoverage 500000) = true ∧
    removePremium ⟨115,115,100,true⟩ = 15 ∧ removePremium ⟨116,116,100,true⟩ = 116 ∧
    facilityLimit 16000000 = 3850000 ∧
    enoughRehabilitation housingRehab2025 ⟨2025,12,31⟩ 17000 2 false = true ∧
    enoughRehabilitation housingRehab2025 ⟨2025,12,31⟩ 16999 2 false = false :=
  by decide +kernel

def oldProject (day : Nat) : HousingAcquisition :=
  ⟨true,⟨2025,1,day⟩,[(.ordinary,⟨2015,1,25⟩),(.inherited,⟨2019,1,1⟩)],false,false,false,
    false,2025,true,false⟩

theorem prior_use_and_rate_elections :
    qualifiesAcquisition (oldProject 25) 2025 = true ∧
    qualifiesAcquisition (oldProject 24) 2025 = false ∧
    qualifiesAcquisition {oldProject 24 with federallyAssisted := true} 2025 = true ∧
    earlierRateElection ⟨⟨2025,1,24⟩,true,false,⟨2025,2,5⟩⟩ {} = true ∧
    earlierRateElection ⟨⟨2025,1,24⟩,true,false,⟨2025,2,6⟩⟩ {} = false := by decide +kernel

end TaxLaw.BusinessCreditsLaw
