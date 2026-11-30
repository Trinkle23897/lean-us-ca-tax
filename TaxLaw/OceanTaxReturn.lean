import TaxLaw.ReplacementShips

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive MaritimeUse where
  | foreignCarriage | otherForeignManagement | providedService
  | integralEquipment | integralInland | integralTerminal | integralOther
  | prescribedSecondary | incidentalShipping | outside
  deriving Repr, DecidableEq, ToJson, FromJson

def integralUse : MaritimeUse → Bool
  | .integralEquipment | .integralInland | .integralTerminal | .integralOther => true
  | _ => false

def secondaryUse : MaritimeUse → Bool
  | .foreignCarriage | .incidentalShipping | .outside => false
  | _ => true

structure VesselGainBasis where
  beforeCurrentDepreciation : Nat
  eligibleStraightLine : Nat
  underPreOct222004Charter : Bool
  grandfatherMethodAmount : Nat
  deriving Repr, ToJson, FromJson

def excludedShipBasis (q : VesselGainBasis) :=
  q.beforeCurrentDepreciation -
    if q.underPreOct222004Charter then q.grandfatherMethodAmount else q.eligibleStraightLine

structure FleetReceipts where
  company : MaritimeCompany
  gross : List (MaritimeUse × Nat)
  otherMemberCore : Nat := 0
  secondaryLimitAllocatedToOthers : Nat := 0
  incidentalLimitAllocatedToOthers : Nat := 0
  attributedNoninterestAndLoss : Nat
  disallowedCredit : Nat
  interest : Nat
  vesselToTotalAssetValue : Markets.Fraction
  gainBasis : List VesselGainBasis
  groupingAndReadjustedItemsVerified : Bool
  deriving Repr, ToJson, FromJson

def receiptsFor (x : FleetReceipts) (f : MaritimeUse → Bool) :=
  ((x.gross.filter (fun s => f s.1)).map Prod.snd).sum

def freightItems (x : FleetReceipts) (kind : MaritimeUse) :=
  receiptsFor x (fun k => k == kind)

def controlledCore (x : FleetReceipts) :=
  freightItems x .foreignCarriage+x.otherMemberCore

def exclusionAvailable (x : FleetReceipts) :=
  x.company.corporation && (maritimeElects x.company || shippingGroupMember x.company)

def freightExclusions (x : FleetReceipts) : Option Elections.OceanRevenue := do
  let group := shippingGroupMember x.company
  let core := freightItems x .foreignCarriage
  let grossBase := controlledCore x
  let secondary := receiptsFor x secondaryUse
  let incidental := freightItems x .incidentalShipping
  guard (exclusionAvailable x && x.groupingAndReadjustedItemsVerified &&
    x.vesselToTotalAssetValue.valid &&
    (group || (x.otherMemberCore+x.secondaryLimitAllocatedToOthers+x.incidentalLimitAllocatedToOthers == 0)) &&
    x.secondaryLimitAllocatedToOthers ≤ grossBase/5 && x.incidentalLimitAllocatedToOthers ≤ grossBase/1000)
  return ⟨core,min secondary (grossBase/5-x.secondaryLimitAllocatedToOthers),
    min incidental (grossBase/1000-x.incidentalLimitAllocatedToOthers),x.attributedNoninterestAndLoss,
    x.interest,x.vesselToTotalAssetValue⟩

-- The secondary and incidental limits have already been allocated
-- across the group. Apply the cap only once.
def admittedFreight (p : Elections.OceanRevenue) := p.core+p.secondary+p.incidental

def qualifiedServiceRows (x : FleetReceipts) : TradeRows :=
  let o := freightExclusions x
  let ok := o.isSome
  let m := o.getD ⟨0,0,0,0,0,⟨0,1⟩⟩
  let portion := fun k => valueIf ok (freightItems x k)
  [[valueIf ok (admittedFreight m)],[valueIf ok m.core],[valueIf ok m.secondary],[valueIf ok m.incidental],
   [portion .foreignCarriage],[traceIf ok "Classify secondary before incidental"],
   [valueIf ok m.secondary,ratioIf ok (controlledCore x) 5],[valueIf ok (receiptsFor x secondaryUse)],
   [portion .otherForeignManagement],[portion .providedService],[valueIf ok (receiptsFor x integralUse)],
   [portion .integralEquipment],[portion .integralInland],[portion .integralTerminal],[portion .prescribedSecondary],
   [traceIf ok "Exclude core from secondary"],[valueIf ok m.incidental],[portion .incidentalShipping],
   [traceIf ok "Incidental outside secondary categories"],
   [ratioIf ok (controlledCore x) 1000,valueIf ok m.incidental],
   [valueIf (ok && shippingGroupMember x.company) (controlledCore x)]]

def excludedShippingRows (x : FleetReceipts) : TradeRows :=
  let o := freightExclusions x
  let ok := o.isSome
  let m := o.getD ⟨0,0,0,0,0,⟨0,1⟩⟩
  let active := maritimeElects x.company
  let group := shippingGroupMember x.company
  let interest := Elections.allocatedInterest m
  let dep := fun grandfather => ((x.gainBasis.filter (fun a => a.underPreOct222004Charter == grandfather)).map
    (fun a => a.beforeCurrentDepreciation-excludedShipBasis a)).sum
  [[valueIf (ok && active) (admittedFreight m)],[valueIf (ok && !active && group) (admittedFreight m)],
   [valueIf ok x.attributedNoninterestAndLoss,valueIf ok x.disallowedCredit],
   [valueIf ok ((x.gainBasis.map excludedShipBasis).sum : Nat)],
   [valueIf ok (dep false)],[valueIf ok (dep true)],
   [valueIf (ok && !group) interest],[valueIf (ok && group) interest]]

def notionalRows (r : VesselAnalysis) : TradeRows :=
  let c := r.operator
  let o := c.ships[r.shipIndex]?
  let ship := o.getD standardShip
  let n := ship.profile.netTons
  let active := maritimeElects c
  let all := c.ships.mapM maritimeDays
  let v := (normalizeShip ship).getD ship.profile
  let selected := o.bind maritimeDays
  let ok := selected.isSome && active
  let i := v.operatingInterest
  let a := v.includedShareAfter883
  [[ratioIf (active && all.isSome) ((all.getD []).sum : Nat) 100],
   [ratioIf ok (selected.getD 0) 100],[ratioIf ok (Elections.millsDaily n) 1000],
   [countIf ok (countedForeignDays ship)],[ratioIf ok a.owned a.total],
   [ratioIf ok (Elections.millsDaily n) 1000],
   [ratioIf ok (4 * min n 25000) 1000],[ratioIf ok (2*(n-25000) : Nat) 1000],
   [ratioIf ok i.owned i.total]]

structure FleetYear where
  companyBeforeAdjustment : Corp.Corporation2025
  book : FleetReceipts
  election1359 : Option ReplacementPurchase := none
  barredShippingNOLBeforeElection : Nat := 0
  otherPerson482 : Bool := false
  ownActivities482 : Bool := false
  -- California already includes its independently recognized gain,
  -- entered as a state adjustment. Federal proceeds are posted here.
  separateReturnsPriorNOLAndCreditRemovalVerified : Bool
  deriving Repr, ToJson, FromJson

structure CompanyTonnage where
  elected : Bool
  group : Bool
  excluded : Nat
  interestDisallowed : Nat
  shippingCents : Nat
  disposition : Option ShipRollover
  usaOrdinaryNet : Nat
  separateTonnageTax : Nat
  federalTotal : Nat
  california : Int
  combined : Int
  deriving Repr, DecidableEq, ToJson

def fleetReturns (x : FleetYear) : Option CompanyTonnage := do
  let company := x.companyBeforeAdjustment
  let q := x.book
  let c := q.company
  let active := maritimeElects c
  let group := shippingGroupMember c
  guard (c.corporation && x.separateReturnsPriorNOLAndCreditRemovalVerified &&
    q.groupingAndReadjustedItemsVerified && c.ceasedAsOperator.isNone && c.through.stamp == 20251231 &&
    c.currentOrGroupTonnageVerified && Elections.validElectionS c.adoption &&
    c.ships.all (·.periodsAndGeographicAllocationVerified) &&
    !Corp.applicable company.us.group && !Corp.largeReceipts company.us.group &&
    company.us.retained.isNone && company.us.regularFTC == 0 && company.us.losses.isEmpty)
  let noRelief : Elections.OceanRevenue := ⟨0,0,0,0,0,⟨0,1⟩⟩
  let m ← if active || group then freightExclusions q else some noRelief
  let excluded := admittedFreight m
  let disallowed := Elections.allocatedInterest m
  let correction := (m.expensesAndLossesAttributableToExclusion : Int)+disallowed-excluded
  let replacement ← x.election1359.mapM (fun r => do
    if active then
      let basis ← q.gainBasis[r.disposedShip]?
      guard (excludedShipBasis basis == r.depreciatedBasis)
    rollShips {r with owner := c})
  let gain := (replacement.map (·.recognized)).getD 0
  let ordinary ← (Corp.calculate {company with
    federalAdjustment := company.federalAdjustment+correction+gain}).toOption
  let tons ← if active then c.ships.mapM maritimeDays else some []
  let extra := Elections.tonTax tons.sum
  return ⟨active,group,excluded,disallowed,tons.sum,replacement,ordinary.federal.netTax,extra,
    ordinary.federal.netTax+extra,ordinary.california.tax,ordinary.netTax+extra⟩

def tonnageTaxRows (x : FleetYear) : TradeRows :=
  let r := fleetReturns x
  let on := r.any (·.elected)
  [[valueIf on ((r.map (·.federalTotal)).getD 0),
    checkIf r.isNone "Reconcile gross income, group allocation, other tax, loss and credit treatment"],
   [valueIf on ((r.map (·.usaOrdinaryNet)).getD 0)],
   [valueIf on ((r.map (·.separateTonnageTax)).getD 0)],
   [ratioIf on 21 100],[ratioIf on ((r.map (·.shippingCents)).getD 0) 100]]

def shipCreditRows (x : FleetYear) : TradeRows :=
  let r := fleetReturns x
  let active := r.any (·.elected)
  [[traceIf active "Treat as separate activity"],
   [valueIf active ((r.map (·.separateTonnageTax)).getD 0)],
   [valueIf (x.barredShippingNOLBeforeElection>0) x.barredShippingNOLBeforeElection],
   [traceIf (x.otherPerson482 || x.ownActivities482) "Apply §482 allocations"],
   [traceIf x.otherPerson482 "Electing corporation and another person"],
   [traceIf x.ownActivities482 "Qualified and other activities of one person"]]

def fleetReturnsRule (k : String) (x : FleetYear) : Option (Resolution CompanyTonnage) := do
  guard (["US:1352","US:1353","US:1354","US:1355","US:1356","US:1357","US:1358","US:1359"].contains k &&
    (k != "US:1359" || x.election1359.isSome))
  let r ← fleetReturns x
  return .onlyWhen true r r

theorem fleetReturns_exact (k : String) (x : FleetYear) (v : CompanyTonnage) :
    resolve (fleetReturnsRule k) x = some v ↔ permits (fleetReturnsRule k) x v :=
  prescribed_effect _ _ _

def merchantAccounts : FleetReceipts :=
  {company := maritimeCompany 16,
   gross := [(.foreignCarriage,20000000),(.otherForeignManagement,1500000),(.providedService,3500000),
     (.incidentalShipping,22000)],
   attributedNoninterestAndLoss := 20000000,disallowedCredit := 0,interest := 100000,
   vesselToTotalAssetValue := ⟨4,5⟩,gainBasis := [⟨1800000,100000,false,0⟩],
   groupingAndReadjustedItemsVerified := true}

def merchantFleet (day : Nat) : FleetYear :=
  {companyBeforeAdjustment := (Elections.carrier 25000).fromGrossAndCostsBeforeExclusions,
   book := {merchantAccounts with company := maritimeCompany day},
   separateReturnsPriorNOLAndCreditRemovalVerified := true}

def carrierReplacing : FleetYear :=
  let x := merchantFleet 16
  {x with
    election1359 := some twoReplacementShips,
    companyBeforeAdjustment := {x.companyBeforeAdjustment with stateAdjustmentBeforeSourcing := 1300000}}

theorem group_shipping_limit_cannot_be_spent_twice :
    let x := {merchantAccounts with
      company := {(maritimeCompany 16) with group52 := true},otherMemberCore := 10000000,
      secondaryLimitAllocatedToOthers := 2000000,incidentalLimitAllocatedToOthers := 18000}
    (freightExclusions x).map (fun m => (m.secondary,m.incidental)) = some (4000000,12000) ∧
      (freightExclusions {x with secondaryLimitAllocatedToOthers := 6000001}).isNone = true :=
  by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem carrier_pays_notional_in_addition :
    (fleetReturns (merchantFleet 16)).map (fun t =>
      (t.excluded,t.interestDisallowed,t.separateTonnageTax)) = some (24020000,80000,5250) ∧
    (fleetReturns (merchantFleet 15)).map (·.excluded) = some 0 ∧
    ((fleetReturns carrierReplacing).bind (·.disposition)).map (·.recognized) = some 600000 :=
  by decide +kernel

inductive TransportationQuestion where
  | tonnageTax (facts : FleetYear)
  | notional (facts : VesselAnalysis)
  | services (facts : FleetReceipts)
  | excluded (facts : FleetReceipts)
  | credit (facts : FleetYear)
  | rollover (facts : ReplacementPurchase)
  deriving Repr, ToJson, FromJson

def freightReturnsPlan : TransportationQuestion → Plan TradeEffect
  | .tonnageTax x => ⟨"US:1352",tonnageTaxRows x⟩
  | .notional x => ⟨"US:1353",notionalRows x⟩
  | .services x => ⟨"US:1356",qualifiedServiceRows x⟩
  | .excluded x => ⟨"US:1357",excludedShippingRows x⟩
  | .credit x => ⟨"US:1358",shipCreditRows x⟩
  | .rollover x => ⟨"US:1359",replacementRows x⟩

abbrev freightReturnsRule := readPlan freightReturnsPlan
theorem freightReturns_cases (k : String) (x : TransportationQuestion) (v : Judgments TradeEffect) :
    resolve (freightReturnsRule k) x = some v ↔ permits (freightReturnsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
