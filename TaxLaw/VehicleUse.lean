import TaxLaw.FuelRecoveries
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
structure RoadUse where
  equippedVehicle : Nat
  equippedNormalTrailer : Nat
  maximumCustomaryLoad : Nat
  governmentTransitQualifiedBodyOrOtherExemption : Bool
  qualifyingAg : Bool
  forestExclusiveAndRegistered : Bool
  reasonableMilesExpected : Nat
  furnishedRequiredForecast : Bool
  actual : Nat
  endInformationFurnishedOrWaived : Bool
  wholeTaxPaid : Bool
  wholePeriodOrdinaryHighwayNoOtherExceptions : Bool
  deriving Repr,ToJson,FromJson
def pounds (q : RoadUse) := q.equippedVehicle + q.equippedNormalTrailer + q.maximumCustomaryLoad
def heavyAnnual (n : Nat) :=
  if n<55000 then 0 else if n>75000 then 550 else 100+22*((n-55000+999)/1000)
def annualCents (x : RoadUse) :=
  if x.governmentTransitQualifiedBodyOrOtherExemption then 0
  else heavyAnnual (pounds x)*(if x.forestExclusiveAndRegistered then 75 else 100)
def cap (x : RoadUse) := if x.qualifyingAg then 7500 else 5000
def hold (textual : Bool) (x : RoadUse) :=
  annualCents x>0 && x.furnishedRequiredForecast &&
    (if textual then decide (x.reasonableMilesExpected<cap x) else decide (x.reasonableMilesExpected≤cap x))
structure RoadTax where
  measuredPounds : Nat
  fullPeriodCents : Nat
  initialSuspensionStatute : Bool
  initialSuspensionInstructions : Bool
  agreedSuspension : Option Bool
  exceedsActualLimit : Bool
  finalTaxCentsIfUnpaid : Option Nat
  endPeriodCreditIfPaidCents : Nat
  deriving Repr,DecidableEq,ToJson
def truckAccount (x : RoadUse) : RoadTax :=
  let full := annualCents x
  let a := hold true x
  let b := hold false x
  let both := if a==b then some a else none
  let excess := decide (x.actual>cap x)
  let small := !excess && x.endInformationFurnishedOrWaived
  let bill := if !small then some full else both.map (fun s => if s then 0 else full)
  ⟨pounds x,full,a,b,both,excess,if x.wholeTaxPaid then none else bill,
      if x.wholeTaxPaid && small then full else 0⟩
theorem equality_conflict (x : RoadUse) (t : annualCents x>0) (n : x.reasonableMilesExpected=cap x)
    (f : x.furnishedRequiredForecast) :
   (truckAccount x).agreedSuspension=none := by simp [truckAccount,hold,t,n,f]
theorem paid_at_ceiling (x : RoadUse) (paid : x.wholeTaxPaid)
    (n : x.actual=cap x) (f : x.endInformationFurnishedOrWaived) :
   (truckAccount x).endPeriodCreditIfPaidCents=annualCents x := by simp [truckAccount,paid,n,f]
def highwayUse : Article "US:4481" :=
   ⟨direct RoadUse.wholePeriodOrdinaryHighwayNoOtherExceptions truckAccount⟩
def weightRoad : Article "US:4482" := ⟨onFacts pounds⟩
def restrictedUse : Article "US:4483" := ⟨highwayUse.rule⟩
def tribes : Article "US:4484" := ⟨Remedy.references ["Subtitle F","7871"]⟩
def vehicleReview (x : RoadUse) : Except String RoadTax :=
  if !x.wholePeriodOrdinaryHighwayNoOtherExceptions || x.equippedVehicle==0 then
     .error "July 2025 to June 2026, full period, no transfers, weight adjustments or intervening events."
  else .ok (truckAccount x)
def loaded (expected actual : Nat) (paid forest : Bool) : RoadUse :=
  ⟨18000,14500,46500,false,false,forest,expected,true,actual,true,paid,true⟩
inductive Body where
  | truck | trailer | tractor
def weighs (n combined : Nat) : Body → Bool
  | .truck => n>33000
  | .trailer => n>26000
  | .tractor => n>19500 || combined>33000
inductive SpecialBody where
  | none | verifiedCamping | specifiedFarm | house | ambulanceOrHearse | mountedConcretePreparation
  | removableTrashOnlyContainer | dualNotPiggyback | mobileMachinery | idlingReduction | insulation (rPerInch : Nat)
def excludedBody : SpecialBody → Bool
  | .none => false
  | .insulation rating => rating≥35
  | _ => true
def bodies : Article "US:4053" := ⟨onFacts excludedBody⟩
def firstSale (firstDispositionAfterProduction resaleOrLongLease deemedSale : Bool) :=
    deemedSale || (firstDispositionAfterProduction && !resaleOrLongLease)
def retailTest : Article "US:4052" :=
  ⟨onFacts (fun q : Bool × Bool × Bool => firstSale q.1 q.2.1 q.2.2)⟩
def haul : Article "US:4051" :=
   ⟨onFacts (fun q : Bool × Nat × Nat × Body × SpecialBody × Nat =>
     let (firstSaleHere,gross,combined,body,special,price4052) := q
     if firstSaleHere && weighs gross combined body && !excludedBody special then 12*price4052 else 0)⟩
def gasTable (mpgTenths : Nat) :=
  if mpgTenths<125 then 7700 else
    [6400,5400,4500,3700,3000,2600,2100,1700,1300,1000].getD ((mpgTenths-125)/10) 0
def inefficient : Article "US:4064" :=
  ⟨direct (fun q : Bool × Nat => q.1) (fun (_taxableAutomobileSaleNoReducedTable,epaModelMPG10) => gasTable epaModelMPG10)⟩
structure Tire where
  highwayRubberMarked : Bool
  exclusiveDefenseOrCoastGuard : Bool
  bias : Bool
  nonSteeringSingleDualReplacementWidthOver13 : Bool
  ratedPounds : Nat
def halfRate (x : Tire) := x.bias || x.nonSteeringSingleDualReplacementWidthOver13
def components : Article "US:4072" := ⟨onFacts (fun x : Tire => (x.highwayRubberMarked,halfRate x))⟩
def servicesOnly : Article "US:4073" := ⟨onFacts Tire.exclusiveDefenseOrCoastGuard⟩
def tires : Article "US:4071" :=
  ⟨direct (fun x : Tire => x.highwayRubberMarked && !x.exclusiveDefenseOrCoastGuard && x.ratedPounds%10==0)
     (fun x => ((x.ratedPounds-3500)/10)*(if halfRate x then 4725 else 9450))⟩ -- thousandths of cent
end TaxLaw.SpecialExcise
