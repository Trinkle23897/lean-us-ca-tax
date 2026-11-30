import TaxLaw.MarketEntries
import TaxLaw.FarmAveraging
import TaxLaw.SelfEarnings

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open TaxCode.Individual
open Elections (Farmer BaseYear BaseReturn)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- 2025 Schedule J prior-year qualified-dividend worksheets. -/
def farmRateBounds : BaseYear → Filing → Nat × Nat
  | .base22,.mfj | .base22,.qss => (83350,517200)
  | .base22,.hoh => (55800,488500)
  | .base22,f => (41675,if f == .mfs then 258600 else 459750)
  | .base23,.mfj | .base23,.qss => (89250,553850)
  | .base23,.hoh => (59750,523050)
  | .base23,f => (44625,if f == .mfs then 276900 else 492300)
  | .base24,.mfj | .base24,.qss => (94050,583750)
  | .base24,.hoh => (63000,551350)
  | .base24,f => (47025,if f == .mfs then 291850 else 518900)

def priorJTax (y : BaseYear) (f : Filing) (ti preferred : Nat) :=
  let (freeBand,fifteen) := farmRateBounds y f
  let normal := ti-preferred
  let ordinary := fun n => (Elections.historicalCents y f n + 50)/100
  let mid := min ti fifteen - max normal freeBand
  let top := ti-max normal fifteen
  min (ordinary ti) (ordinary normal+(15*mid+50)/100+(20*top+50)/100)

structure FarmEquipment where
  ordinary : Int
  capital : Int
  landOrLandRight : Bool
  regularSubstantialUse : Bool
  businessContinuesOrReasonableAfterCessation : Bool
  deriving Repr, ToJson, FromJson

def usedOnFarm (v : FarmEquipment) :=
  !v.landOrLandRight && v.regularSubstantialUse && v.businessContinuesOrReasonableAfterCessation

structure FarmElection where
  resident : Personal.Input
  farming263Ae4 : Bool
  commercialFishing : Bool
  estateOrTrust : Bool
  nonSaleNet : Int
  dispositions : List FarmEquipment
  elected : Nat
  electedCapital : Nat
  attributableNetCapital : Nat
  overallNetCapital : Nat
  preferred2025 : Nat
  y22 : BaseReturn × Nat
  y23 : BaseReturn × Nat
  y24 : BaseReturn × Nat
  priorAdjustedNormalOrPreferredOnly : Bool
  shortYear : Bool := false
  deriving Repr, ToJson, FromJson

def farmAttributable (x : FarmElection) :=
  (x.nonSaleNet+((x.dispositions.filter usedOnFarm).map (fun d => d.ordinary+d.capital)).sum).toNat

def allowsScheduleJ (x : FarmElection) (ti : Nat) :=
  !x.estateOrTrust && (x.farming263Ae4 || x.commercialFishing) &&
    x.priorAdjustedNormalOrPreferredOnly && !x.shortYear && x.elected > 0 &&
    x.elected ≤ min ti (farmAttributable x) && x.electedCapital ≤ x.elected &&
    x.electedCapital ≤ min x.overallNetCapital (min x.preferred2025 x.attributableNetCapital)

def averagedJ (x : FarmElection) (ti : Nat) : Elections.FarmChange :=
  let prior := fun (y : BaseYear) (b : BaseReturn × Nat) =>
    let tax := priorJTax y b.1.filing (b.1.taxableAfterPriorSchedules+(x.elected+1)/3).toNat
      (b.2+(x.electedCapital+1)/3)
    (tax : Int)-b.1.taxAfterPriorSchedules
  let now := C.regularTax x.resident.base.household.filing (ti-x.elected : Nat)
    (x.preferred2025-x.electedCapital : Nat)
  let changes := [prior .base22 x.y22,prior .base23 x.y23,prior .base24 x.y24]
  ⟨now,changes,max 0 (now+changes.sum)⟩

structure FarmerTaxes where
  totalTaxable : Nat
  directRegular : Int
  scheduleJ : Elections.FarmChange
  federalWithJ : Int
  california : Int
  combined : Int
  deriving Repr, DecidableEq, ToJson

def annualFarmer (x : FarmElection) : Option FarmerTaxes := do
  let t ← (Personal.calculate x.resident).toOption
  let us := t.federal.line
  let ti := us.taxableIncome.toNat
  guard (allowsScheduleJ x ti && Markets.supported x.resident &&
    us.nonrefundableCredits == 0 && us.refundableCredits == 0 &&
    us.regularTax == C.regularTax x.resident.base.household.filing us.taxableIncome x.preferred2025)
  let j := averagedJ x ti
  let change := j.line23-us.regularTax
  return ⟨ti,us.regularTax,j,us.netTax+change,t.california.netTax,t.netTax+change⟩

def annualFarmerRule (k : String) (x : FarmElection) : Option (Resolution FarmerTaxes) := do
  guard (k == "US:1301")
  let v ← annualFarmer x
  return .onlyWhen true v v

theorem annualFarmer_exact (k : String) (x : FarmElection) (v : FarmerTaxes) :
    resolve (annualFarmerRule k) x = some v ↔ permits (annualFarmerRule k) x v :=
  prescribed_effect _ _ _

def farmElectionRows (x : FarmElection) : TradeRows :=
  let o := annualFarmer x
  let ok := o.isSome
  let j := (o.map (·.scheduleJ)).getD ⟨0,[],0⟩
  let used := x.dispositions.filter usedOnFarm
  [[valueIf ok j.line23,checkIf (!ok && !x.estateOrTrust) "Confirm election cap, prior returns, special rates, dates and AMT"],
   [valueIf ok j.line4],ratioIf ok x.elected 3 :: j.baseYearChanges.map (valueIf ok),
   [traceIf ok "Carry these adjustments into later Schedule J base years"],
   [valueIf ok (farmAttributable x)],[valueIf ok x.elected],[valueIf ok (farmAttributable x)],
   [valueIf ok x.electedCapital],[valueIf ok (used.map (fun d => d.ordinary+d.capital)).sum],
   [traceIf x.estateOrTrust "Ineligible estate or trust"],[traceIf x.farming263Ae4 "§263A(e)(4) business"],
   [traceIf x.commercialFishing "Commercial fishing under 16 USC 1802"],
   [traceIf ok "Regulatory computation order"],[valueIf ok j.baseYearChanges.sum],
   [checkIf x.shortYear "Apply regulations on short tax year"]]

structure EmploymentReferences where
  nonresidentAlien : Bool
  net30k : Int
  listedPossession : Bool
  deriving Repr, ToJson, FromJson

def employmentReferences (x : EmploymentReferences) : TradeRows :=
  [[traceIf true "Self-Employment Contributions Act of 1954"],
   [traceIf true "Return rules in §6017",traceIf (SE.fileSE x.nonresidentAlien x.net30k) "§6017 filing threshold met"],
   [traceIf x.listedPossession "See §7651 for collection in the Virgin Islands, Guam, American Samoa or Puerto Rico"]]

def fromFishingReturn (x : Farmer) : FarmElection :=
  ⟨x.person,false,x.individualQualifiedFarmerOrFisher,false,x.taxableFromEligibleSourcesExcludingLand,
   [],x.allocate,0,0,0,0,(x.y2022,0),(x.y2023,0),(x.y2024,0),x.yearsOrdinaryNoOtherTaxOrCreditDependence,false⟩

def gearDisposition : FarmElection :=
  let source := fromFishingReturn (Elections.fish 0)
  let p := source.resident
  let wages := p.base.household
  let income := {p with base := {p.base with household := {wages with longTermGains := 30030}}}
  {source with
    resident := income,nonSaleNet := 89970,dispositions := [⟨0,30030,false,true,true⟩],
    electedCapital := 30030,attributableNetCapital := 30030,overallNetCapital := 30030,preferred2025 := 30030}

theorem vessel_proceeds_and_base_rate :
    farmAttributable gearDisposition = 120000 ∧
    farmAttributable {gearDisposition with dispositions := [⟨0,30030,true,true,true⟩]} = 89970 ∧
    priorJTax .base22 .single 41775 41775 = 15 := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem electing_gear_gain :
    (annualFarmer gearDisposition).map (·.scheduleJ.baseYearChanges) = some [3393,3379,3367] :=
  by decide +kernel

theorem schedule_j_agrees_for_regular_income :
    let fish := Elections.fish (-7000)
    (annualFarmer (fromFishingReturn fish)).map (·.scheduleJ) =
      (Elections.farmReturn fish).toOption.map (·.averaged) :=
  by decide +kernel

inductive FarmingElection where
  | average (facts : FarmElection)
  | selfEmployed (facts : EmploymentReferences)
  deriving Repr, ToJson, FromJson

def farmAndFishPlan : FarmingElection → Plan TradeEffect
  | .average x => ⟨"US:1301",farmElectionRows x⟩
  | .selfEmployed x => ⟨"US:1403",employmentReferences x⟩

abbrev farmAndFishRule := readPlan farmAndFishPlan
theorem farmAndFish_cases (k : String) (x : FarmingElection) (v : Judgments TradeEffect) :
    resolve (farmAndFishRule k) x = some v ↔ permits (farmAndFishRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
