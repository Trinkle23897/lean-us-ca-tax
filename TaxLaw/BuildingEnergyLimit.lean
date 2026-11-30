import TaxLaw.ResidenceDeductions

/- IRC §179D and Form 7205, calendar years 2025–26. Amounts in
   cents, area in whole square feet. Retain both the statutory
   subtraction and the published Form 7205 worksheet calculation. -/
namespace TaxLaw.IncomeDeductionsLaw
open Lean
open California (Date)

inductive EnergyClaimant where
  | owner | governmentDesigner | tribalOrANCorpDesigner | exemptOrgDesigner
  deriving Repr, DecidableEq, ToJson, FromJson

inductive BuildingWork where
  | lighting | climateVentilationHotWater | envelope | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure BuildingCertificate where
  referenceStandardYear : Nat
  withinScope901 : Bool
  costReductionBP : Nat
  approvedManual : Bool
  softwareDesignerCertified : Bool
  producesFilingForms : Bool
  suppliesNotice : Bool
  ownerExplainedFeaturesAndAnnualCosts : Bool
  prescribedCertification : Bool
  inspectedAndTested : Bool
  individualRecognizedByCertifiedOrganization : Bool
  planFullyImplemented : Bool
  deriving Repr, ToJson, FromJson

def listedSoftware (c : BuildingCertificate) :=
  c.softwareDesignerCertified && c.producesFilingForms && c.suppliesNotice
def ordinaryCertificate (c : BuildingCertificate) :=
  c.referenceStandardYear == 2007 && c.withinScope901 && 2500 ≤ c.costReductionBP &&
    c.costReductionBP ≤ 10000 && c.approvedManual && listedSoftware c &&
    c.ownerExplainedFeaturesAndAnnualCosts && c.prescribedCertification && c.inspectedAndTested &&
    c.individualRecognizedByCertifiedOrganization

structure Retrofit where
  planDate : Date
  originalService : Date
  electedProperly : Bool
  writtenByQualifiedArchitectOrEngineer : Bool
  expectedReductionBP : Nat
  baselineDay : Date
  weatherAdjustedBaselineBtu : Nat
  annualSiteIntensityAndStatusCertifiedAsRequired : Bool
  finalDay : Date
  finalBtu : Nat
  deriving Repr, ToJson, FromJson

def oldBuilding (r : Retrofit) :=
  r.originalService.valid && r.planDate.valid &&
  (ISO.afterMonths r.originalService 60).stamp ≤ r.planDate.stamp
def baselineWindow (service : Date) (r : Retrofit) :=
  r.baselineDay.valid && r.baselineDay.stamp ≤ service.stamp &&
  service.stamp < (ISO.afterMonths r.baselineDay 12).stamp
def finalWindow (service : Date) (r : Retrofit) :=
  r.finalDay.valid && (ISO.afterMonths service 12).stamp < r.finalDay.stamp
def qualifiesRetrofit (service : Date) (r : Retrofit) :=
  r.electedProperly && oldBuilding r && service.valid && 20221231 < r.planDate.stamp &&
  r.planDate.stamp ≤ service.stamp && r.writtenByQualifiedArchitectOrEngineer &&
  2500 ≤ r.expectedReductionBP && r.expectedReductionBP ≤ 10000 &&
  baselineWindow service r && finalWindow service r &&
  r.annualSiteIntensityAndStatusCertifiedAsRequired && 0 < r.weatherAdjustedBaselineBtu &&
  4*r.finalBtu ≤ 3*r.weatherAdjustedBaselineBtu

structure PriorEnergyExpense where
  taxableYearEndingIn : Nat
  byOtherTaxpayer : Bool
  cents : Nat
  deriving Repr, ToJson, FromJson

structure EnergyProject where
  taxYear : Nat
  work : BuildingWork
  usLocation : Bool
  constructionBegins : Date
  installationBegins : Date
  placed : Date
  depreciableOrDeemedEligibleForDesigner : Bool
  prevailingWagesAndCorrectionsVerified : Bool
  apprenticeshipSatisfiedOrExcused : Bool
  claimant : EnergyClaimant
  principalDesignerAndSignedAllocation : Bool
  allocatedCents : Nat
  soleOwnerOrDesignerAndPriorDeductionsVerified : Bool
  squareFeet : Nat
  -- Cost for (a), adjusted aggregate property basis for (f).
  propertyCents : Nat
  prior : List PriorEnergyExpense
  certificate : BuildingCertificate
  retro : Option Retrofit
  deriving Repr, ToJson, FromJson

def designer (x : EnergyProject) := x.claimant != .owner
def pwa (x : EnergyProject) := x.prevailingWagesAndCorrectionsVerified && x.apprenticeshipSatisfiedOrExcused
def pwaException (x : EnergyProject) := x.installationBegins.valid && x.installationBegins.stamp < 20230129
def energyYears (x : EnergyProject) :=
  x.constructionBegins.valid && x.installationBegins.valid && x.placed.valid &&
  x.installationBegins.stamp ≤ x.placed.stamp && x.constructionBegins.stamp ≤ x.placed.stamp &&
  x.constructionBegins.stamp ≤ 20260630 && (x.taxYear == 2025 || x.taxYear == 2026)
def energyBasis (x : EnergyProject) :=
  energyYears x && x.usLocation && x.work != .other && x.depreciableOrDeemedEligibleForDesigner &&
  x.squareFeet > 0 && x.soleOwnerOrDesignerAndPriorDeductionsVerified &&
  (!designer x || x.principalDesignerAndSignedAllocation)

def buildingDeductionAvailable (x : EnergyProject) :=
  energyBasis x &&
  match x.retro with
  | none => x.placed.year == x.taxYear && ordinaryCertificate x.certificate
  | some r => r.finalDay.year == x.taxYear && qualifiesRetrofit x.placed r

structure Rate179D where
  first : Nat
  step : Nat
  maximum : Nat
  deriving Repr, DecidableEq

-- Rev. Procs. 2024-40 §2.26 and 2025-32. Each component indexed
-- separately. The enhanced rate is a separate table.
def indexed179D (year : Nat) (enhanced : Bool) : Rate179D :=
  match year with
  | 2025 => if enhanced then ⟨290,12,581⟩ else ⟨58,2,116⟩
  | 2026 => if enhanced then ⟨297,12,594⟩ else ⟨59,2,119⟩
  | _ => ⟨0,0,0⟩

def cents179D (x : EnergyProject) := indexed179D x.taxYear (pwaException x || pwa x)

-- Form 7205 line 1(c), percentage to two places, then worksheet
-- 2a, fraction to two places. Test actual 25% eligibility first.
def buildingBP (x : EnergyProject) :=
  match x.retro with
  | none => x.certificate.costReductionBP
  | some r =>
    let b := r.weatherAdjustedBaselineBtu
    ((b-r.finalBtu)*20000 + b)/(2*b)
def perFoot179D (x : EnergyProject) :=
  let rate := cents179D x
  min rate.maximum (rate.first+rate.step*((buildingBP x+50)/100-25))

def in179DWindow (year : Nat) (e : PriorEnergyExpense) :=
  let endYear := e.taxableYearEndingIn
  year ≤ endYear+3 && (endYear < year || (e.byOtherTaxpayer && endYear == year))
def prior179D (x : EnergyProject) :=
  ((x.prior.filter (in179DWindow x.taxYear)).map PriorEnergyExpense.cents).sum
def prior7205 (x : EnergyProject) :=
  let length := if designer x then 4 else 3
  ((x.prior.filter (fun e => e.taxableYearEndingIn < x.taxYear &&
    x.taxYear ≤ e.taxableYearEndingIn+length)).map PriorEnergyExpense.cents).sum
def room179D (x : EnergyProject) :=
  perFoot179D x * x.squareFeet - prior179D x
def room7205 (x : EnergyProject) :=
  let full := (indexed179D x.taxYear true).maximum
  min (perFoot179D x * x.squareFeet) (full*x.squareFeet-prior7205 x)
def allowableEnergy (x : EnergyProject) (room : Nat) :=
  if !buildingDeductionAvailable x then 0
  else min x.propertyCents (if designer x then min room x.allocatedCents else room)
def energyExpense (x : EnergyProject) := allowableEnergy x (room179D x)
def formExpense (x : EnergyProject) := allowableEnergy x (room7205 x)

theorem statutory_energy_ceiling (x : EnergyProject) :
    energyExpense x ≤ room179D x ∧ energyExpense x ≤ x.propertyCents ∧
    (designer x → energyExpense x ≤ x.allocatedCents) := by
  unfold energyExpense allowableEnergy
  by_cases e : buildingDeductionAvailable x <;> by_cases d : designer x <;>
    simp [e,d] <;> omega

theorem energy_sunset (x : EnergyProject) (h : x.constructionBegins.stamp > 20260630) :
    energyExpense x = 0 := by
  have out : ¬(x.constructionBegins.stamp ≤ 20260630) := Nat.not_le.mpr h
  simp [energyExpense,allowableEnergy,buildingDeductionAvailable,energyBasis,energyYears,out]

def upgradeSample (apprentices : Bool) : EnergyProject :=
  ⟨2025,.envelope,true,⟨2024,1,1⟩,⟨2024,4,1⟩,⟨2025,2,20⟩,true,true,apprentices,
   .owner,false,0,true,10000,5000000,[],
   ⟨2007,true,4000,true,true,true,true,true,true,true,true,true⟩,none⟩

def retrofitSample (day : Nat) : EnergyProject :=
  { upgradeSample true with
    placed := ⟨2024,8,1⟩
    retro := some ⟨⟨2024,1,1⟩,⟨2019,1,1⟩,true,true,2500,⟨2024,3,1⟩,8000,true,⟨2025,8,day⟩,6000⟩ }

theorem energy_prior_and_retrofit :
    let x := {upgradeSample true with prior:=[⟨2022,false,100000⟩]}
    energyExpense x = 4600000 ∧ formExpense x = 4700000 ∧
    energyExpense (retrofitSample 1) = 0 ∧ energyExpense (retrofitSample 2) = 2900000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
