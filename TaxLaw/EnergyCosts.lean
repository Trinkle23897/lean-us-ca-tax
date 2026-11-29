import TaxLaw.OpeningBusiness

namespace TaxLaw.Improvement
open SourceReading Lean

structure Efficiency where
  domesticCommercialCertifiedEECBPService2025 : Bool
  eligibleOwner : Bool
  areaSquareFeet : Nat
  certifiedSavingsBP : Nat
  installationBeganBeforeJan292023OrMeetsWagesAndApprenticeship : Bool
  eligibleCost : Nat
  previousOwn3TaxYears : Nat
  previousOthers4TaxYearsThroughCurrent : Nat
  deriving Repr, ToJson, FromJson

/-- Form 7205 worksheet. Test actual savings before rounding
    the decimal fraction to two places. Amount in cents per ft². -/
def centsPerFoot (pwa : Bool) (bp : Nat) :=
  let points := (bp+50)/100-25
  if bp < 2500 then 0 else if pwa then min 581 (290+points*12) else min 116 (58+points*2)

structure EfficiencyResult where
  centsRate : Nat
  capThisBuilding : Nat
  room : Nat
  deducted : Nat
  basisLeft : Nat
  deriving DecidableEq, Repr, ToJson

def building (x : Efficiency) : EfficiencyResult :=
  let price := centsPerFoot x.installationBeganBeforeJan292023OrMeetsWagesAndApprenticeship x.certifiedSavingsBP
  let total := (price*x.areaSquareFeet+50)/100
  let room := total-x.previousOwn3TaxYears-x.previousOthers4TaxYearsThroughCurrent
  let d := min room x.eligibleCost
  ⟨price,total,room,d,x.eligibleCost-d⟩

theorem exact_minimum (x : Efficiency) (low : x.certifiedSavingsBP < 2500) :
    (building x).deducted = 0 := by simp [building,centsPerFoot,low]

theorem building_bounded (x : Efficiency) :
    (building x).deducted ≤ (building x).capThisBuilding ∧
      (building x).deducted + (building x).basisLeft = x.eligibleCost := by
  simp only [building]; omega

def screen (x : Efficiency) := x.domesticCommercialCertifiedEECBPService2025 && x.eligibleOwner &&
  x.areaSquareFeet > 0 && x.certifiedSavingsBP ≤ 10000
def energy : Article "US:179D" := ⟨direct screen building⟩
def eligible (x : Efficiency) : Except String EfficiencyResult :=
  if screen x then .ok (building x) else .error "Review certified commercial property, allocations and owner"
def retrofitExample (bp : Nat) (pwa := true) : Efficiency :=
  ⟨true,true,80000,bp,pwa,400000,50000,0⟩

structure Refiner where
  smallAndElected : Bool
  incurredWithinApplicableEPAWindow : Bool
  costYear : Nat
  qualifiedCosts : Nat
  averageBarrels2002 : Nat

def lowSulfur (x : Refiner) :=
  if !x.smallAndElected || !x.incurredWithinApplicableEPAWindow || x.costYear < 2003 ||
    x.costYear > 2009 then 0
  else (x.qualifiedCosts*3*(50000-(x.averageBarrels2002-155000))+100000)/200000

def fuel : Article "US:179B" := ⟨direct (fun _ => true) lowSulfur⟩

structure Legacy where
  placedYear : Nat
  allOtherHistoricalEligibilityAndElection : Bool
  cost : Nat

def half (lastYear : Nat) (x : Legacy) :=
  if x.allOtherHistoricalEligibilityAndElection && x.placedYear ≤ lastYear then (x.cost+1)/2 else 0
def refinery : Article "US:179C" := ⟨direct (fun _ => true) (half 2013)⟩
def mine : Article "US:179E" := ⟨direct (fun _ => true) (half 2017)⟩

theorem no_new_claim (x : Legacy) (f : Refiner) (y : x.placedYear = 2025) (t : f.costYear = 2025) :
    half 2013 x = 0 ∧ half 2017 x = 0 ∧ lowSulfur f = 0 := by simp [half,lowSulfur,y,t]

inductive Work where
  | screenProduction (no2257RecordRequirement : Bool) (episode : Option Nat)
  | liveScriptedTaxable (venuesUnderOrAt3000 total : Nat)
  | sound (producedAndRecordedUS : Bool)

structure Production where
  work : Work
  begunByEndOf2025AndInEffectivePeriod : Bool
  election : Bool
  totalCompensation : Nat
  qualifyingCompensation : Nat
  significantInQualifyingArea : Bool
  cost : Nat
  previouslyClaimedForThisProduction : Nat
  otherCurrentSoundCostsClaimed : Nat

def productionCap (x : Production) :=
  let domestic := x.totalCompensation > 0 && x.qualifyingCompensation*4 ≥ x.totalCompensation*3
  let regular := if x.significantInQualifyingArea then 20000000 else 15000000
  if !x.election || !x.begunByEndOf2025AndInEffectivePeriod then 0 else match x.work with
  | .sound true => min (150000-x.previouslyClaimedForThisProduction) (150000-x.otherCurrentSoundCostsClaimed)
  | .sound false => 0
  | .screenProduction ok ep =>
    if ok && domestic && !ep.any (fun n => n == 0 || n > 44) then regular-x.previouslyClaimedForThisProduction else 0
  | .liveScriptedTaxable small count =>
    if small ≤ count && small*2 > count && domestic then regular-x.previouslyClaimedForThisProduction else 0

theorem sound_cap (x : Production) (h : x.work = .sound true) :
    productionCap x ≤ 150000-x.otherCurrentSoundCostsClaimed := by
  unfold productionCap; simp only [h]; split <;> omega

def productions : Article "US:181" :=
  ⟨direct (fun x => x.qualifyingCompensation ≤ x.totalCompensation)
    (fun x => min x.cost (productionCap x))⟩

end TaxLaw.Improvement
