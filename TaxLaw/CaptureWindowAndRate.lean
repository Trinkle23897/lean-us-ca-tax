import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

structure PowerBaseline where
  unitService : Date
  designAtFullOutput : Nat
  annualizedMassForRecentUnit : Nat
  annualMassLastTwelveYears : List Nat
  designedCapture : Nat
  approvedAdjustedBaseline : Option Nat
  deriving Repr, ToJson, FromJson

def baselineAge (p : PowerBaseline) (construction : Date) :=
  if construction.stamp ≤ (ISO.afterMonths p.unitService 12).stamp then 0
  else if construction.stamp ≤ (ISO.afterMonths p.unitService 36).stamp then 1 else 2
def powerBaseline (p : PowerBaseline) (d : Date) : Nat × Nat :=
  match p.approvedAdjustedBaseline with
  | some m => (m,1)
  | none =>
    match baselineAge p d with
    | 0 => (3*p.designAtFullOutput,5)
    | 1 => (p.annualizedMassForRecentUnit,1)
    | _ => (((p.annualMassLastTwelveYears.mergeSort (· ≥ ·)).take 3).sum,3)
def baselineKnown (p : PowerBaseline) (d : Date) :=
  p.unitService.valid && (ISO.afterMonths p.unitService 12).valid &&
    (ISO.afterMonths p.unitService 36).valid && (powerBaseline p d).1 > 0 &&
    (baselineAge p d != 2 || p.approvedAdjustedBaseline.isSome ||
      (3 ≤ p.annualMassLastTwelveYears.length && p.annualMassLastTwelveYears.length ≤ 12))
def designCapturesEnough (p : PowerBaseline) (d : Date) :=
  let b := powerBaseline p d
  baselineKnown p d && 4*p.designedCapture*b.2 ≥ 3*b.1

inductive CaptureSite where
  | industrial | generator (baseline : PowerBaseline) | directAir
  deriving Repr, ToJson, FromJson
inductive OxideDisposition where
  | storage | recovery | fixation | conversion | approvedMarket
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One capture train, one disposition or separately allocated share.
    Facility totals are annual threshold quantities. The creditable
    portion excludes recycled material and is limited by verified use. -/
structure CaptureClaim where
  yearBegan : Date
  facilityService : Date
  equipmentService : Date
  facilityLabor : LaborCompliance
  equipmentLabor : LaborCompliance
  plannedEquipmentOriginally : Bool
  site : CaptureSite
  deliberateSubsurfaceRelease : Bool
  naturalPhotosynthesis : Bool
  use : OxideDisposition
  otherwiseReleasedOrAmbientCo2 : Bool
  verifiedAtBothEnds : Bool
  disposedSecurely : Bool
  qualifiedRecovery : Bool
  domesticUS : Bool
  possession : Bool
  annualCaptured : Nat
  annualUtilized : Nat
  facilityEmissions : Nat
  capacityBefore2018 : Nat
  ownInitialTonsInPeriod : Nat
  lifecycleIsolatedOrDisplaced : Option Nat
  ownerEnsuredCaptureAndDisposition : Bool
  assignedToDisposer : Bool
  electPriorRates : Bool
  elect2018ForPreviouslyUnclaimedFacility : Bool
  firstClaimAfterDisasterElection : Option Date
  disasterAndCessationAfterService : Bool
  noEarlierEquipmentClaim : Bool
  specifiedForeign : Bool
  influencedExcludingContractControl : Bool
  funding : TaxExemptFunding
  quantitiesTimingAndElectionsConfirmed : Bool
  recapture : Option Nat
  deriving Repr, ToJson, FromJson

def captureGenerator (x : CaptureClaim) :=
  match x.site with | .generator p => some p | _ => none
def captureType (x : CaptureClaim) : Production.Facility :=
  match x.site with
  | .industrial => .other
  | .generator p => .power (designCapturesEnough p x.equipmentLabor.began)
  | .directAir => .air
def utilityUse (x : CaptureClaim) := x.use != .storage && x.use != .recovery
def electDeemed2018 (x : CaptureClaim) :=
  x.elect2018ForPreviouslyUnclaimedFacility && x.facilityService.stamp < 20180209 &&
    x.annualCaptured ≥ 500000
def effectiveService (x : CaptureClaim) : Date :=
  if electDeemed2018 x then ⟨2018,2,9⟩ else x.equipmentService
def disasterReset (x : CaptureClaim) := x.use == .storage && x.disasterAndCessationAfterService &&
  x.noEarlierEquipmentClaim && x.firstClaimAfterDisasterElection.isSome &&
    (effectiveService x).stamp ≥ 20180209
def captureStart (x : CaptureClaim) :=
  if disasterReset x then x.firstClaimAfterDisasterElection.getD (effectiveService x) else effectiveService x
def additionalTons (x : CaptureClaim) :=
  x.facilityService.stamp < 20180209 && x.equipmentService.stamp ≥ 20180209 && !electDeemed2018 x
def eligiblePeriodTons (x : CaptureClaim) :=
  if additionalTons x then x.annualCaptured-x.capacityBefore2018 else x.annualCaptured
def usedTons (x : CaptureClaim) :=
  if utilityUse x then min x.ownInitialTonsInPeriod (x.lifecycleIsolatedOrDisplaced.getD 0)
  else if x.disposedSecurely && (x.use == .storage || x.qualifiedRecovery) then x.ownInitialTonsInPeriod else 0
def modernThreshold (x : CaptureClaim) :=
  x.facilityLabor.began.stamp > 20220816 || x.equipmentLabor.began.stamp > 20220816
def tonRequirement (x : CaptureClaim) :=
  if modernThreshold x then Production.enough x.annualCaptured (captureType x)
  else (captureType x != .air && x.facilityEmissions ≤ 500000 && x.annualUtilized ≥ 25000) ||
    x.annualCaptured ≥ (if (captureGenerator x).isSome then 500000 else 100000)
def captureKnown (x : CaptureClaim) :=
  x.quantitiesTimingAndElectionsConfirmed && fundingKnown x.funding &&
    x.yearBegan.valid && x.yearBegan.year == 2025 && x.facilityService.valid && x.equipmentService.valid &&
    x.facilityLabor.began.valid && x.equipmentLabor.began.valid &&
    x.facilityLabor.began.stamp ≤ x.facilityService.stamp &&
    x.equipmentLabor.began.stamp ≤ x.equipmentService.stamp &&
    (captureStart x).valid && (ISO.afterMonths (captureStart x) 144).valid &&
    x.ownInitialTonsInPeriod ≤ eligiblePeriodTons x && x.annualUtilized ≤ x.annualCaptured &&
    (!utilityUse x || x.lifecycleIsolatedOrDisplaced.isSome) &&
    (!modernThreshold x || !(captureGenerator x).any (fun p => !baselineKnown p x.equipmentLabor.began))
def blockedCapture (x : CaptureClaim) :=
  x.yearBegan.stamp > 20250704 && (x.specifiedForeign || x.influencedExcludingContractControl)
def validCaptureSite (x : CaptureClaim) :=
  x.facilityLabor.began.year < 2033 && (x.equipmentLabor.began.year < 2033 || x.plannedEquipmentOriginally) &&
    (captureType x != .air || !(x.deliberateSubsurfaceRelease || x.naturalPhotosynthesis))
def qualifyingCapture (x : CaptureClaim) :=
  captureKnown x && validCaptureSite x && tonRequirement x && !blockedCapture x &&
    (effectiveService x).stamp ≥ 20180209 && (captureStart x).year ≤ 2025 &&
    (ISO.afterMonths (captureStart x) 144).stamp > x.yearBegan.stamp &&
    (x.domesticUS || x.possession) && x.otherwiseReleasedOrAmbientCo2 &&
    x.verifiedAtBothEnds && x.ownerEnsuredCaptureAndDisposition

def wageMultiplierQ (x : CaptureClaim) :=
  let f := x.facilityLabor
  let e := x.equipmentLabor
  (effectiveService x).year > 2022 &&
    (if beforeGuidance f then beforeGuidance e || fullPwa e else fullPwa f && fullPwa e)
def centsPerTon (x : CaptureClaim) :=
  let natural := x.use == .storage
  let d := effectiveService x
  let unit :=
    if x.electPriorRates then (if natural then 2843 else 1421)
    else if d.year < 2023 then (if natural then 4696 else 3254)
    else 100*Production.perTon ⟨captureType x,d,natural,x.annualCaptured,usedTons x,false,true⟩
  unit * pwaMultiplier (wageMultiplierQ x)
def calendarCapture (x : CaptureClaim) :=
  if qualifyingCapture x then fundedCredit x.funding (DRD.ratio (centsPerTon x) 100 (usedTons x)) else 0

theorem recycled_volume_excluded (x : CaptureClaim) :
    usedTons x ≤ x.ownInitialTonsInPeriod := by
  unfold usedTons
  split <;> (try split) <;> omega

def capturedCO2 (day : Nat) : CaptureClaim :=
  ⟨⟨2025,1,1⟩,⟨2025,6,1⟩,⟨2025,7,day⟩,recordedWork 180,recordedWork 180,true,.directAir,
    false,false,.approvedMarket,true,true,false,false,true,false,1000,1000,0,0,1000,some 850,
    true,true,false,false,none,false,true,false,false,⟨0,1⟩,true,some 0⟩

theorem air_capture_parity_and_lifecycle :
    calendarCapture (capturedCO2 4) = 110500 ∧ calendarCapture (capturedCO2 5) = 153000 ∧
    calendarCapture {(capturedCO2 5) with naturalPhotosynthesis := true} = 0 ∧
    calendarCapture {(capturedCO2 5) with lifecycleIsolatedOrDisplaced := some 2000} = 180000 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
