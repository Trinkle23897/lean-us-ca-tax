import TaxLaw.FleetIncome
namespace TaxLaw.Elections
open Lean SourceReading
open California (Date)

structure Area where
  outsideMSA : Bool
  agricultureUponConsultation : Bool
  mostPopulousCity : Nat
  nominatedPopulation : Nat
  squareMilesHundredths : Nat
  contiguousStates : Nat
  parcels : Nat
  distressedAndDistrictCondition : Bool
  qualifyingAlaskaHawaiiBlockGroups : Bool
  separateParcelPovertyOK : Bool
def agriculturalSecretary (x : Area) := x.outsideMSA || x.agricultureUponConsultation
def populationBound (x : Area) :=
  if agriculturalSecretary x then 30000 else min 200000 (max 50000 (x.mostPopulousCity/10))
structure Poverty where
  population : Nat
  percentageBP : Nat
  commercialIndustrialZoningBP : Nat
def firstTwo (p : Poverty) (floor : Nat) :=
  p.population == 0 || (p.population < 2000 && p.commercialIndustrialZoningBP > 7500) ||
     p.percentageBP ≥ floor
def census (parts : List Poverty) :=
  !parts.isEmpty && parts.all (fun p => firstTwo p 2000) &&
    (parts.filter (fun p => firstTwo p 2500)).length*10 ≥ 9*parts.length &&
    (parts.filter (fun p => p.population > 0 && p.percentageBP ≥ 3500)).length*2 ≥ parts.length
def geography (x : Area) (parts : List Poverty) :=
  let rural := agriculturalSecretary x
  x.nominatedPopulation ≤ populationBound x && (x.qualifyingAlaskaHawaiiBlockGroups ||
   (x.distressedAndDistrictCondition && x.squareMilesHundredths ≤ (if rural then 100000 else 2000) &&
    x.contiguousStates > 0 && x.contiguousStates ≤ (if rural then 3 else 2) &&
    x.parcels > 0 && x.parcels ≤ (if rural && x.contiguousStates > 1 then 1 else 3) &&
    x.separateParcelPovertyOK && census parts))
def censusLimits : Article "US:1392" :=
  ⟨direct (fun x : Bool × Area × List Poverty => x.1)
    (fun x => geography x.2.1 x.2.2)⟩
def ruralAgency : Article "US:1393" :=
  ⟨direct (fun _ => true) (fun p => if agriculturalSecretary p then "Agriculture" else "HUD")⟩
def ending (empower : Bool) (start : Date) (localLimit revoked : Option Date) :=
  let first := start.year+if start.month == 1 && start.day == 1 then 0 else 1
  let final := if empower then 20251231 else (first+9)*10000+1231
  min final (min ((localLimit.map Date.stamp).getD final) ((revoked.map Date.stamp).getD final))
def designation : Article "US:1391" :=
  ⟨direct (fun x : Bool × Date × Option Date × Option Date => x.2.1.valid)
      (fun x => ending x.1 x.2.1 x.2.2.1 x.2.2.2)⟩
theorem geographic_exception (x : Area) (tracts : List Poverty) (p : x.qualifyingAlaskaHawaiiBlockGroups) :
    geography x tracts ↔ x.nominatedPopulation ≤ populationBound x := by
  simp [geography,p]

-- §1397C(b) entity, after inclusion of qualifying contiguous uses,
-- and exclusion of eligible collectibles inventory / working capital.
structure Enterprise where
  corporationOrPartnershipActiveEligibleTradesInZone : Bool
  activeGross : Markets.Fraction
  substantialPropertyServicesIntangibles : Bool
  zoneEmployees : Markets.Fraction
  averageBasis : Nat
  collectiblesNotInventory : Nat
  disqualifiedFinancial : Nat
def qualifyingEnterprise (x : Enterprise) :=
  x.corporationOrPartnershipActiveEligibleTradesInZone && x.activeGross.valid &&
   2*x.activeGross.owned ≥ x.activeGross.total && x.substantialPropertyServicesIntangibles &&
   x.zoneEmployees.valid && 100*x.zoneEmployees.owned ≥ 35*x.zoneEmployees.total &&
   20*x.collectiblesNotInventory < x.averageBasis && 20*x.disqualifiedFinancial < x.averageBasis
def enterprise : Article "US:1397C" := ⟨direct (fun _ => true) qualifyingEnterprise⟩
def enterpriseAsset (eligible168 activeZone purchaseAfter originalOrThreeMonthLeaseback : Bool)
    (opening basisAdded24 : Nat) :=
  eligible168 && activeZone && ((purchaseAfter && originalOrThreeMonthLeaseback) ||
    basisAdded24 > max opening 5000)
def renovation : Article "US:1397D" :=
  ⟨direct (fun _ => true) (fun x : Bool × Bool × Bool × Bool × Nat × Nat =>
    enterpriseAsset x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)⟩
def regulations : Article "US:1397F" :=
  ⟨direct (fun _ : Nat × Nat => true)
    (fun x => (decide (x.1 ≥ x.2),["limitCombinedSubsidies","preventAbuse","inadvertentFailures"]))⟩
end TaxLaw.Elections
