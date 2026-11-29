import TaxLaw.FractionFleet
namespace TaxLaw.AssetSitus
open SourceReading Procedure Merchants Lean
structure Freight where
 inTransitPersonalOnLien : Bool
 intrastateWaterGoodsBusiness : Bool
 carrierCustodyOrControlAndManagement : Bool
 productionOrShippingCounty : Nat
 ownsRealBeyondPossessoryThere : Bool
 domicile : Nat
 viaAgentOrWarehouse : Bool
 deriving Repr,ToJson,FromJson
def inTransit (x : Freight) := x.inTransitPersonalOnLien && x.intrastateWaterGoodsBusiness &&
 x.carrierCustodyOrControlAndManagement
def residence (x : Freight) :=
 if x.ownsRealBeyondPossessoryThere then x.productionOrShippingCounty else x.domicile
def situsCounty (x : Freight) := if inTransit x then some (residence x) else none
theorem goods_situs (q : Freight) (h : inTransit q) (real : q.ownsRealBeyondPossessoryThere=false) :
 situsCounty q = some q.domicile := by simp [situsCounty,h,residence,real]
structure Vessel where
 ferryConnections : List Nat
 documentationRequired : Bool
 documentedCounty : Option Nat
 outsideCaliforniaDocument : Bool
 inStateOwnerAndUsesWaters : Bool
 regularMultiplePorts : Bool
 properHabitualMooringNotice : Bool
 habitualCounty : Option Nat
 deriving Repr,ToJson,FromJson
-- Empty answer means situs under these rules unresolved.
def site (q : Vessel) : List Nat :=
 let stations := q.ferryConnections.eraseDups
 if stations.length≥2 then stations
 else if !q.documentationRequired then q.habitualCounty.toList
 else if q.outsideCaliforniaDocument then []
 else if q.properHabitualMooringNotice && !q.regularMultiplePorts then q.habitualCounty.toList
 else q.documentedCounty.toList
structure Transport where
 taxableVessel : Vessel
 goods : Freight
 stationaryFacilityCounty : Nat
 deriving Repr,ToJson,FromJson
structure Counties where
 equalShipShares : List Nat
 assessedInState1138 : Bool
 stationaryFerryProperty : Option Nat
 goodsCounty : Option Nat
 fileWithAgentOrWarehouse : Bool
 deriving Repr,ToJson,DecidableEq
def ports (q : Transport) :=
 let s := q.taxableVessel
 let f := q.goods
 Counties.mk (site s) (s.outsideCaliforniaDocument && s.inStateOwnerAndUsesWaters)
  (if s.ferryConnections.eraseDups.length≥2 then some q.stationaryFacilityCounty else none)
  (situsCounty f) (inTransit f && f.viaAgentOrWarehouse)
def ferry (localLand : Bool) : Transport :=
 ⟨⟨[1,2],true,some 1,false,true,true,true,some 2⟩,⟨true,true,true,1,localLand,3,true⟩,2⟩
def carrier : Article "CA:1016" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (transportsGoods,byWater,withinState) := q
    transportsGoods && byWater && withinState)⟩
def cargo : Article "CA:1017" :=
  ⟨onFacts inTransit⟩
def owner : Article "CA:1018" :=
  ⟨direct inTransit residence⟩
def freightSite : Article "CA:1019" :=
  ⟨onFacts situsCounty⟩
def manifest : Article "CA:1020" :=
  ⟨direct inTransit (fun q => if q.viaAgentOrWarehouse then "copy to agent or warehouse for assessor" else "report to county of receipt assessor")⟩
def content : Article "CA:1021" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (description,value,consignor,consignee) := q
    description && value && consignor && consignee)⟩
def transitPenalty : Article "CA:1022" :=
  ⟨onFacts (fun articleViolated : Bool => if articleViolated then some "misdemeanor" else none)⟩
def crossing : Article "CA:1136" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (lawful,regularPassengersAndFreightByWater,fixedTermini) := q
    lawful && regularPassengersAndFreightByWater && fixedTermini==2)⟩
def ferryboat : Article "CA:1137" :=
  ⟨direct (fun x : Transport => x.taxableVessel.ferryConnections.eraseDups.length>1) ports⟩
def outsideDocumentation : Article "CA:1138" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (nonState,partlyInState,resident) := q
    nonState && partlyInState && resident)⟩
def mooringNotice : Article "CA:1139" :=
  ⟨direct (fun x : Vessel => x.properHabitualMooringNotice) site⟩
def documentPort : Article "CA:1140" :=
  ⟨direct (fun x : Vessel => x.regularMultiplePorts || !x.properHabitualMooringNotice) site⟩
def notDocumented : Article "CA:1141" :=
  ⟨direct (fun x : Vessel => !x.documentationRequired) site⟩
end TaxLaw.AssetSitus
