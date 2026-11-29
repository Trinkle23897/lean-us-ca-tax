import TaxLaw.PaymentsLedger

namespace TaxLaw.Marketplace
open SourceReading Lean
open California (Date)

inductive Engine where
  | fuelCell | leanBurn | lightHybrid | heavyHybrid | alternative

def soldBy : Engine → Nat
  | .fuelCell => 20211231
  | .heavyHybrid => 20091231
  | _ => 20101231

def oldAuto : Article "US:30B" :=
  ⟨direct (fun p : Engine × Date × Nat => p.2.1.valid && p.2.1.stamp ≤ soldBy p.1)
    (fun p => p.2.2)⟩

theorem prior_purchases (kind : Engine) : soldBy kind < 20250101 := by cases kind <;> decide

structure Plug where
  placed : Date
  builtFrom : Date
  eligibleTractUSOriginalUseAndFuel : Bool
  businessDepreciable : Bool
  mainHome : Bool
  electedOut : Bool
  payAndApprenticeship : Bool
  itemCost : Nat
  deducted179 : Nat
  deriving Repr, FromJson, ToJson

def stationOpen (s : Plug) :=
  s.placed.valid && s.builtFrom.valid && s.builtFrom.stamp ≤ s.placed.stamp &&
  20230101 ≤ s.placed.stamp && s.placed.stamp ≤ 20260630 &&
  s.eligibleTractUSOriginalUseAndFuel && !s.electedOut &&
  (s.businessDepreciable || s.mainHome) && s.deducted179 ≤ s.itemCost
def stationCost (q : Plug) :=
  let rate := if !q.businessDepreciable || q.payAndApprenticeship ||
    q.builtFrom.stamp < 20230129 then 30 else 6
  let credit := min (if q.businessDepreciable then 100000 else 1000)
    (DRD.ratio rate 100 (q.itemCost-q.deducted179))
  if stationOpen q then credit else 0

structure Locations where
  items : List Plug
  regularAfterSubpartAAndForeign : Nat
  tentative : Nat
  noMixedUseSaleTransferOrElection6417 : Bool
  deriving Repr, FromJson, ToJson
structure Charging where
  personalAvailable : Nat
  personalUsed : Nat
  business38 : Nat
  basisCutByItem : List Nat
  deriving Repr, ToJson, DecidableEq

def charged (q : Locations) :=
  let earned := fun b =>
    ((q.items.filter (fun u => u.businessDepreciable == b)).map stationCost).sum
  let home := earned false
  Charging.mk home (min home (q.regularAfterSubpartAAndForeign-q.tentative)) (earned true)
    (q.items.map stationCost)

def infrastructure : Article "US:30C" :=
  ⟨direct Locations.noMixedUseSaleTransferOrElection6417 charged⟩

theorem basis_before_limit (s : Locations) (t : Nat) :
    (charged {s with tentative := t}).basisCutByItem = (charged s).basisCutByItem := rfl

structure Fleet where
  acquired : Date
  placed : Date
  received30D : Bool
  certifiedUSUseVINVehicleTypeNotResale : Bool
  depreciableOrEligibleExemptNotLeased : Bool
  fuelCell : Bool
  qualifyingPlugBatteryWh : Nat
  gasOrDieselEngine : Bool
  gvwr : Nat
  initialBasis : Nat
  verifiedIncrementalCost : Nat
  deriving Repr, FromJson, ToJson

def eligibleFleet (x : Fleet) :=
  let small := x.gvwr < 14000
  x.acquired.valid && x.placed.valid && x.acquired.stamp ≤ x.placed.stamp &&
    20230101 ≤ x.acquired.stamp && x.acquired.stamp ≤ 20250930 && !x.received30D &&
    x.certifiedUSUseVINVehicleTypeNotResale && x.depreciableOrEligibleExemptNotLeased &&
    (x.fuelCell || (if small then 7000 else 15000) ≤ x.qualifyingPlugBatteryWh)

def vehicleGrant (x : Fleet) :=
  let n := DRD.ratio (if x.gasOrDieselEngine then 15 else 30) 100 x.initialBasis
  if eligibleFleet x then min n (min (if x.gvwr < 14000 then 7500 else 40000)
    x.verifiedIncrementalCost) else 0
def employerClean : Article "US:45W" := ⟨direct eligibleFleet vehicleGrant⟩

structure Complex where
  acquiredForResidentialUse : Date
  qualifiedNewUSHomeAndConstruction : Bool
  star : Bool
  zero : Bool
  multifamily : Bool
  prevailingWages : Bool
  noCostsShared47Or48a : Bool
def homeGrant (x : Complex) :=
  if !x.qualifiedNewUSHomeAndConstruction || !x.noCostsShared47Or48a ||
      !x.acquiredForResidentialUse.valid || x.acquiredForResidentialUse.stamp > 20260630 then 0
  else (if x.zero then 1000 else if x.star then 500 else 0) *
    (if !x.multifamily || x.prevailingWages then 5 else 1)

def energyHouse : Article "US:45L" :=
  ⟨direct (fun q => q.acquiredForResidentialUse.stamp ≥ 20230101)
    (fun q => (homeGrant q,homeGrant q,0,"general basis and section 42 basis reductions"))⟩

structure FleetYear where
  businessVehicle : Fleet
  refueling : Locations
  allEligibilityDatesCostsConfirmed : Bool
  deriving Repr, FromJson, ToJson
structure FleetResult where
  road : Nat
  roadBasis : Nat
  stations : Charging
  businessCombinedBeforeLimits : Nat
  deriving Repr, ToJson, DecidableEq

def garage (x : FleetYear) : Except String FleetResult := do
  let p := x.businessVehicle
  let l := x.refueling
  if !x.allEligibilityDatesCostsConfirmed || !p.acquired.valid || !p.placed.valid2025 ||
      p.acquired.stamp > p.placed.stamp || !l.noMixedUseSaleTransferOrElection6417 ||
      !l.items.all (fun s => s.builtFrom.valid && s.placed.valid2025 &&
        s.builtFrom.stamp ≤ s.placed.stamp && s.deducted179 ≤ s.itemCost) then
    throw "Review contract, payment, eligible tract, prevailing wages, item boundaries, original use and costs"
  let road := vehicleGrant p
  let c := charged l
  return ⟨road,p.initialBasis-road,c,road+c.business38⟩

def install (late : Bool) (heavy : Bool) (pwa := true) : FleetYear :=
  let d := Date.mk 2025 10 14
  let car := Fleet.mk (if late then ⟨2025,10,1⟩ else ⟨2025,9,30⟩) d false true true false
    15000 false (if heavy then 14000 else 13999) 95000 22000
  let home := Plug.mk d ⟨2025,9,1⟩ true false true false false 4000 0
  let business := Plug.mk d ⟨2025,9,1⟩ true true false false pwa 30000 10000
  ⟨car,⟨[home,business,business],14000,13400,true⟩,true⟩

theorem road_and_equipment :
    (garage (install false false)).toOption.map FleetResult.businessCombinedBeforeLimits = some 19500 ∧
    (garage (install false true)).toOption.map FleetResult.businessCombinedBeforeLimits = some 34000 ∧
    (garage (install true true)).toOption.map FleetResult.businessCombinedBeforeLimits = some 12000 :=
  by decide +kernel

end TaxLaw.Marketplace
