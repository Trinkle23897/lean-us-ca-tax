import TaxLaw.FleetIncome
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure ShippingNotice where
  informed : Date
  returnDueExtended : Date
  declaredPauseAndIntent : Bool
  abandoned : Option Date := none
  resumed : Option Date := none
  deriving Repr, ToJson, FromJson

def timelyShipNotice (v : ShippingNotice) :=
  v.declaredPauseAndIntent && v.informed.valid && v.returnDueExtended.valid &&
    v.informed.stamp ≤ v.returnDueExtended.stamp

def shippingPauseEnd (v : ShippingNotice) : Option Date :=
  match v.abandoned,v.resumed with
  | some a,some b => some (if a.stamp ≤ b.stamp then a else b)
  | a,b => a <|> b

structure ShipCalendar where
  profile : Elections.Vessel
  ownedOrChartered : Bool
  operatingAgreement : Bool := false
  bareboatSurplusMonths : Option Nat := none
  charteredBackToGroup : Bool := false
  qualifyingUltimateOperator : Bool := false
  viaPartnership : Bool := false
  viaOtherConduit : Bool := false
  holderShareBP : Nat := 10000
  greatLakesAndSeawayDays : Nat := 0
  zoneElection : Bool := false
  earlierForeignOrZoneUse : Bool := false
  temporaryVoyage : Option ShippingNotice := none
  idleDays : Nat := 0
  temporaryCessation : Option ShippingNotice := none
  periodsAndGeographicAllocationVerified : Bool
  deriving Repr, ToJson, FromJson

def zoneTrade (x : ShipCalendar) :=
  x.zoneElection && x.greatLakesAndSeawayDays>0
def otherTradeDays (x : ShipCalendar) :=
  x.profile.otherDomesticDays + if zoneTrade x then 0 else x.greatLakesAndSeawayDays
def temporaryMaritimeUse (x : ShipCalendar) :=
  x.earlierForeignOrZoneUse && x.temporaryVoyage.any timelyShipNotice &&
    otherTradeDays x>0 && otherTradeDays x ≤ 30
def shortSurplus (x : ShipCalendar) :=
  x.bareboatSurplusMonths.any (fun n => n>0 && n≤36)
def idleAllowed (x : ShipCalendar) :=
  x.idleDays>0 && x.temporaryCessation.any timelyShipNotice
def countedForeignDays (x : ShipCalendar) :=
  x.profile.foreignTradeDays +
    if !zoneTrade x && temporaryMaritimeUse x then otherTradeDays x else 0

/-- Normalize the dates which qualify under §1355(b),(c).
    Foreign and equivalently treated days are kept separately for
    the notional tax. Zone-only use preserves vessel eligibility. -/
def normalizeShip (x : ShipCalendar) : Option Elections.Vessel := do
  let p := x.profile
  let conduit := x.viaPartnership || x.viaOtherConduit
  let traffic := p.foreignTradeDays+p.otherDomesticDays+x.greatLakesAndSeawayDays
  let effectiveDays := traffic + if idleAllowed x then x.idleDays else 0
  let bareboat := (shortSurplus x || x.charteredBackToGroup) && x.qualifyingUltimateOperator
  guard (x.periodsAndGeographicAllocationVerified && (x.ownedOrChartered || x.operatingAgreement) &&
    (conduit || x.holderShareBP == 10000) && x.holderShareBP > 0 && x.holderShareBP ≤ 10000 &&
    traffic+x.idleDays ≤ 365 && (otherTradeDays x == 0 || temporaryMaritimeUse x) &&
    p.operatingInterest.valid && (!x.zoneElection || x.greatLakesAndSeawayDays>0))
  let q := {p with
    foreignTradeDays := effectiveDays,otherDomesticDays := 0,
    operatingInterest := ⟨p.operatingInterest.owned*x.holderShareBP,p.operatingInterest.total*10000⟩,
    surplusTermAtMostThreeOrReturnedToGroup := bareboat}
  guard (Elections.qualifyingUse q)
  return q

def maritimeDays (x : ShipCalendar) : Option Nat := do
  let v ← normalizeShip x
  return Elections.deemedCents {v with foreignTradeDays := countedForeignDays x}

structure MaritimeCompany where
  corporation : Bool
  ships : List ShipCalendar
  adoption : Elections.ElectionS
  group52 : Bool := false
  anotherMemberElecting : Bool := false
  currentOrGroupTonnageVerified : Bool
  ceasedAsOperator : Option Date := none
  through : Date := ⟨2025,12,31⟩
  deriving Repr, ToJson, FromJson

def activityMet (x : MaritimeCompany) :=
  let e := x.adoption
  x.currentOrGroupTonnageVerified &&
    Elections.shippingActivity e.firstElectionYear e.priorOwnedOrBareboat e.previousOwnedOrBareboat

def operatorBeforeCessation (x : MaritimeCompany) :=
  x.through.valid2025 && x.ceasedAsOperator.all (fun d => d.valid && d.stamp>x.through.stamp) &&
    x.ships.any (fun v => (normalizeShip v).isSome) && activityMet x

def maritimeElects (x : MaritimeCompany) :=
  let a := x.adoption
  let group := x.group52 && x.anotherMemberElecting
  x.corporation && operatorBeforeCessation x && Elections.validElectionS a &&
    Elections.effectiveS {a with groupTimelyOrContinuing := a.groupTimelyOrContinuing || group}

def shippingGroupMember (x : MaritimeCompany) :=
  x.group52 && (maritimeElects x || x.anotherMemberElecting)

def maritimeElectionRows (x : MaritimeCompany) : TradeRows :=
  let e := x.adoption
  let current := maritimeElects x
  let revoke := e.revoked.isSome && Elections.validElectionS e
  let rev := e.revoked.getD x.through
  let ordinary := revoke && e.prospectiveRevocation.isNone
  let first := Elections.revokedFrom rev e.prospectiveRevocation
  let stopped := x.ceasedAsOperator.any (fun d => d.stamp ≤ x.through.stamp)
  [[traceIf (x.corporation && operatorBeforeCessation x) "Eligible operator may elect"],
   [traceIf current "Effective election"],[traceIf e.groupTimelyOrContinuing "Prescribed election form"],
   [dateIf current x.through],[traceIf e.groupTimelyOrContinuing "Filed by extended due date or continuing"],
   [traceIf (shippingGroupMember x) "Bind all qualifying operators in controlled group"],
   [dateIf revoke rev],[countIf ordinary first],
   [countIf (ordinary && first == rev.year) first],[countIf (ordinary && first != rev.year) first],
   [countIf (revoke && !ordinary) first],
   [traceIf stopped "Terminate on loss of operator status"],[dateIf stopped (x.ceasedAsOperator.getD x.through)],
   [checkIf stopped "Annualize pre-cessation tax period"],
   [traceIf (!e.secretaryConsents && e.taxYearNumberAfterTerminatedYear.any (·<5))
     "Operator and successor blocked before fifth following year"]]

structure VesselAnalysis where
  operator : MaritimeCompany
  shipIndex : Nat
  deriving Repr, ToJson, FromJson

def standardShip : ShipCalendar :=
  {profile := ⟨true,true,50000,25000,⟨1,1⟩,250,0,false,false,false,⟨1,1⟩⟩,
   ownedOrChartered := true,periodsAndGeographicAllocationVerified := true}

def shippingNoticeRows (x : Option ShippingNotice) (use : Bool) : TradeRows :=
  let v := x.getD ⟨⟨2025,1,1⟩,⟨2025,1,1⟩,false,none,none⟩
  let active := use && x.any timelyShipNotice
  let last := shippingPauseEnd v
  [[traceIf active "Electing company continues qualifying use"],
   [traceIf active "Temporary change notified"],[traceIf active "Declared intent to resume"],
   [dateIf active v.returnDueExtended],[dateIf (active && last.isSome) (last.getD v.informed)],
   [dateIf (active && v.abandoned.isSome) (v.abandoned.getD v.informed)],
   [dateIf (active && v.resumed.isSome) (v.resumed.getD v.informed)]]

def charterRows (r : VesselAnalysis) : TradeRows :=
  let c := r.operator
  let candidate := c.ships[r.shipIndex]?
  let x := candidate.getD {standardShip with periodsAndGeographicAllocationVerified := false}
  let p := x.profile
  let a := normalizeShip x
  let s := candidate.isSome
  let eligible := s && a.isSome
  let b := s && p.bareboatOut
  let active := maritimeElects c
  let e := c.adoption
  let recent := e.priorOwnedOrBareboat
  let before := e.previousOwnedOrBareboat
  let qualified := c.corporation && operatorBeforeCessation c
  let z := s && zoneTrade x
  let tmp := s && temporaryMaritimeUse x
  let flow := x.viaPartnership || x.viaOtherConduit
  [[traceIf qualified "Qualifying corporation",checkIf (!s) "Select vessel by index in fleet"],
   [traceIf active "Electing corporation"],[traceIf (shippingGroupMember c) "Electing group"],
   [traceIf c.group52 "§52 group disregarding §52(a)(1) and (2)"],
   [traceIf qualified "Qualifying vessel operator"],[traceIf eligible "Qualifying vessel in operation"],
   [traceIf (activityMet c) "Shipping activity test met"],[countIf eligible p.deadweight],
   [traceIf (s && p.usDocumented) "US documented"],[countIf s (p.otherDomesticDays+x.greatLakesAndSeawayDays)],
   [countIf s p.foreignTradeDays],[traceIf eligible "Operation"],
   [traceIf (eligible && !b) "Qualifying use by operator"],
   [traceIf (s && x.ownedOrChartered) "Owned or chartered"],[traceIf x.operatingAgreement "Operating services"],
   [countIf eligible ((a.map (·.foreignTradeDays)).getD 0)],
   [traceIf (b && eligible) "Bareboat charter out allowed"],
   [countIf (b && shortSurplus x) (x.bareboatSurplusMonths.getD 0)],
   [traceIf (b && x.charteredBackToGroup) "Direct or subchartered back to controlled group"],
   [traceIf (b && x.qualifyingUltimateOperator) "Ultimate charterer uses qualifying vessel"],
   [traceIf (activityMet c) "Required prior-year tonnage tests"],
   [ratioIf (!e.firstElectionYear) before.owned before.total],
   [ratioIf e.firstElectionYear recent.owned recent.total],
   [traceIf c.group52 "Combine tonnage as one operator"],[ratioIf c.currentOrGroupTonnageVerified recent.owned recent.total],
   [traceIf flow "Conduit treatment"],[traceIf flow "Attribute vessel operation"],
   [traceIf flow "Attribute activities"],[ratioIf flow x.holderShareBP 10000],
   [traceIf x.viaOtherConduit "Extend to other pass-through"]] ++
    shippingNoticeRows x.temporaryCessation (active && idleAllowed x) ++
    shippingNoticeRows x.temporaryVoyage (active && !z && tmp) ++
   [[traceIf (s && !z && otherTradeDays x>30) "No temporary-use rule above 30 domestic days"],
    [traceIf z "Zone election"],[countIf z (x.greatLakesAndSeawayDays+if tmp then otherTradeDays x else 0)],
    [traceIf z "Zone rule supersedes subsection (f)"],
    [traceIf (z && tmp) "Temporary non-zone domestic activity"]] ++
    shippingNoticeRows x.temporaryVoyage (active && z && tmp) ++
   [[traceIf (z && otherTradeDays x>30) "Non-zone domestic days exceed 30"],
    [traceIf z "Allocate between activities by regulatory method"],[traceIf z "Qualified zone"],
    [countIf z x.greatLakesAndSeawayDays],[traceIf z "Great Lakes Waterway and St. Lawrence Seaway"],
    [checkIf (s && !x.periodsAndGeographicAllocationVerified) "Confirm group, vessel and period allocations"]]

def maritimeCompany (day : Nat) : MaritimeCompany :=
  {corporation := true,ships := [standardShip],adoption := (Elections.carrier 25000 day).adoption,
   currentOrGroupTonnageVerified := true}

def zoneShip (extra : Nat) : ShipCalendar :=
  {standardShip with
    profile := {standardShip.profile with otherDomesticDays := extra},
    greatLakesAndSeawayDays := 55,zoneElection := true,earlierForeignOrZoneUse := true,
    temporaryVoyage := some ⟨⟨2026,4,1⟩,⟨2026,4,15⟩,true,none,some ⟨2025,10,18⟩⟩}

def zoneAnalysis (days : Nat) : VesselAnalysis :=
  ⟨{(maritimeCompany 16) with ships := [zoneShip days]},0⟩

theorem zone_preserves_status_but_excludes_domestic_days :
    maritimeDays (zoneShip 30) = some 2500000 ∧
    maritimeDays (zoneShip 31) = none ∧
    maritimeDays {(zoneShip 30) with greatLakesAndSeawayDays := 0,zoneElection := false} = some 2800000 :=
  by decide +kernel

theorem one_vessel_cutoff :
    maritimeElects (maritimeCompany 15) = false ∧ maritimeElects (maritimeCompany 16) = true ∧
    maritimeDays {standardShip with profile := {standardShip.profile with deadweight := 5999}} = none :=
  by decide +kernel

inductive MerchantQualification where
  | elect (facts : MaritimeCompany)
  | operate (facts : VesselAnalysis)
  deriving Repr, ToJson, FromJson

def vesselElectionsPlan : MerchantQualification → Plan TradeEffect
  | .elect x => ⟨"US:1354",maritimeElectionRows x⟩
  | .operate x => ⟨"US:1355",charterRows x⟩

abbrev vesselElectionsRule := readPlan vesselElectionsPlan
theorem vesselElections_cases (k : String) (x : MerchantQualification) (v : Judgments TradeEffect) :
    resolve (vesselElectionsRule k) x = some v ↔ permits (vesselElectionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
