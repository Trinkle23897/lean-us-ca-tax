import TaxLaw.EnergyEquipmentEfficiency
import TaxLaw.EarlierRenewableSales

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

/-- One 2025 property with separately established unit, project and
    low-income facility capacity. Convert thermal and equivalent output
    under Treas. Reg. §1.48-13 before using watts. -/
structure LegacyInvestment where
  project : OlderProject
  equipment : EnergyEquipment
  basis : EquipmentBasis
  meetsApplicableStandardsAtAcquisition : Bool
  subjectTo49or50Restriction : Bool
  unitNetWatts : Nat
  award : CapacityAward
  allocationProgramYear : Nat := 0
  solarOrWindOnlyFacility : Bool := false
  associatedStorage : Bool := false
  awardFacilityWatts : Nat := 0
  grantReceivedThisYear : Nat := 0
  grantEarlierDetermined : Nat := 0
  grantEarlierApplied : Nat := 0
  fiveYearRecaptureOrCorrectionIssue : Bool := false
  progressPaymentsOrPreOctober2008Basis : Bool := false
  netCapacityAndQualifiedBasisVerified : Bool
  deriving Repr, ToJson, FromJson

def assetGrant (x : LegacyInvestment) := x.project.cashGrant1603 || x.grantReceivedThisYear > 0
def energyInterconnection (x : LegacyInvestment) :=
  let generation := [PowerAsset.geothermal,.solarPower,.fuelCell,.microturbine,
                     .combined,.smallWind,.wasteHeat,.electricStore,.electedRenewable]
  if generation.contains x.equipment.kind && x.unitNetWatts > 0 then
    interconnectCost x.basis.qualifiedCapitalInterconnectionPlacedThisYear x.unitNetWatts else 0
def excludedPriorProperty (x : LegacyInvestment) :=
  if x.equipment.kind == .electricStore then x.equipment.store.existingBasis else 0
def investmentBasis48 (x : LegacyInvestment) :=
  x.basis.placedBasis - x.basis.rehabilitation47 - excludedPriorProperty x + energyInterconnection x
def assetSmall (x : LegacyInvestment) :=
  generatingType x.equipment.kind && x.project.netWatts > 0 && x.project.netWatts < 1000000
def legacyPwa (x : LegacyInvestment) := assetSmall x || beforeGuidance x.project.labor || constructionPwa x.project.labor
def investmentRepairReview (x : LegacyInvestment) :=
  x.fiveYearRecaptureOrCorrectionIssue || reviewInvestmentRepairs x.project.labor (assetSmall x)

def assetDetailsKnown (x : LegacyInvestment) :=
  let b := x.basis
  projectTermsKnown x.project && x.netCapacityAndQualifiedBasisVerified &&
    b.rehabilitation47 + excludedPriorProperty x ≤ b.placedBasis &&
    (b.qualifiedCapitalInterconnectionPlacedThisYear == 0 || x.unitNetWatts > 0) &&
    x.grantEarlierApplied ≤ x.grantEarlierDetermined &&
    (x.equipment.kind != .electedRenewable || resourceKnown x.equipment.renewable) &&
    (x.equipment.kind != .electedHydrogen || (x.equipment.designedEmissions1000.isSome &&
      x.equipment.hydrogen.any cleanKnown))
def investmentAllowedByElection (p : OlderProject) :=
  p.election == .oldInvestment &&
    !p.priorOrCurrent.any (fun c => c == .renewable || c == .cleanOutput || c == .cleanInvestment)
def assetBasisOK (x : LegacyInvestment) :=
  let kind := x.equipment.kind
  if kind == .electedRenewable || kind == .electedHydrogen then eligibleEquipment x.basis
  else x.basis.depreciable && (x.basis.constructed || x.basis.originalUseAcquisition)
def legacyInvestmentEligible (x : LegacyInvestment) :=
  let e := x.equipment
  let p := x.project
  assetDetailsKnown x && investmentAllowedByElection p &&
    (p.domestic || p.possession) && !assetGrant x && !x.subjectTo49or50Restriction &&
    !x.progressPaymentsOrPreOctober2008Basis && p.service.year == 2025 && assetBasisOK x &&
    x.meetsApplicableStandardsAtAcquisition && e.conformsToTechnicalDefinition &&
    assetTechnology p e && legacyBaseRate e p.labor.began > 0

def solarOrSmallWind (e : EnergyEquipment) :=
  e.kind == .solarPower || e.kind == .smallWind || (e.kind == .electedRenewable && e.renewable.source == .solar)
def assetLowIncome (x : LegacyInvestment) :=
  let e := x.equipment
  legacyInvestmentEligible x && x.solarOrWindOnlyFacility && x.awardFacilityWatts > 0 &&
    (windElection e || solarOrSmallWind e ||
       (storageType e.kind && x.associatedStorage)) &&
    (x.allocationProgramYear == 2023 || x.allocationProgramYear == 2024) &&
    x.award.allocationReceived.any (fun d => d.year ≥ x.allocationProgramYear)
def lowIncomeAmount48 (x : LegacyInvestment) :=
  assignedBonus x.award x.project.service (assetLowIncome x) x.awardFacilityWatts (investmentBasis48 x)
def equipmentPercent (x : LegacyInvestment) :=
  let p := x.project
  let base := legacyBaseRate x.equipment p.labor.began
  let b := if x.equipment.kind == .electedHydrogen then 0 else olderEnergyBonuses p (offshoreElection x.equipment)
  if base == 0 then 0 else pwaMultiplier (legacyPwa x) * (base+200*b)

def capacityLimited48 (x : LegacyInvestment) (n : Nat) :=
  let w := x.project.nameplateWatts
  match x.equipment.kind with
  | .fuelCell => min n (3*w)
  | .microturbine => min n (DRD.ratio 1 5 w)
  | .combined => combinedCredit x.equipment.combined n
  | _ => n
def investmentBeforeBonds48 (x : LegacyInvestment) :=
  capacityLimited48 x (DRD.ratio (equipmentPercent x) 10000 (investmentBasis48 x)+lowIncomeAmount48 x)
def reducedForBonds48 (x : LegacyInvestment) :=
  let n := investmentBeforeBonds48 x
  if newBondLaw x.project then fundedCredit x.project.funding n else n
/-- Form 3468 Part VI line 30 applies to 2024 starts. -/
def electivePct48 (x : LegacyInvestment) :=
  let p := x.project
  if p.products.directPay6417 && p.labor.began.year == 2024 && !assetSmall x &&
     !legacyContent p (offshoreElection x.equipment) && !directPayRelief p.products then 90 else 100
def legacyInvestment (x : LegacyInvestment) :=
  if legacyInvestmentEligible x then DRD.ratio (electivePct48 x) 100 (reducedForBonds48 x) else 0

theorem one_legacy_election (x : RenewableClaim) (s : LegacyInvestment) (same : x.project = s.project) :
    legacyOutput x = 0 ∨ legacyInvestment s = 0 := by
  cases eqn : s.project.election <;>
    simp [legacyOutput,legacyInvestment,earlierOutputEligible,legacyInvestmentEligible,
          electionAllowsProduction,investmentAllowedByElection,same,eqn]

def earlySolarInvestment (start : Date) : LegacyInvestment :=
  let p := olderSolar .oldInvestment
  let e := (cleanFacility .oldInvestment 15).basis
  {project := {p with labor := {p.labor with began := start}},
   equipment := {kind := .solarPower,conformsToTechnicalDefinition := true},basis := e,
   meetsApplicableStandardsAtAcquisition := true,subjectTo49or50Restriction := false,unitNetWatts := 1000000,
   award := {(discountedPower 39999) with allocationReceived := some ⟨2024,11,14⟩},
   allocationProgramYear := 2024,solarOrWindOnlyFacility := true,awardFacilityWatts := 1000000,
   netCapacityAndQualifiedBasisVerified := true}

theorem solar_start_cutoffs :
    legacyInvestment (earlySolarInvestment ⟨2024,12,31⟩) = 51000 ∧
    legacyInvestment (earlySolarInvestment ⟨2025,6,15⟩) = 34000 ∧
    equipmentPercent (earlySolarInvestment ⟨2025,6,16⟩) = 0 ∧
    legacyInvestment (earlySolarInvestment ⟨2025,6,16⟩) = 0 := by decide +kernel

theorem no_residual_bonus (x : LegacyInvestment)
    (zero : legacyBaseRate x.equipment x.project.labor.began = 0) : legacyInvestment x = 0 := by
  simp [legacyInvestment,legacyInvestmentEligible,zero]

end TaxLaw.BusinessCreditsLaw
