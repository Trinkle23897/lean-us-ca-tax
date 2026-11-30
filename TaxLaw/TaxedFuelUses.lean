import TaxLaw.DyedFuelAndTankFees
import TaxLaw.CollectedAndRefundable

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

inductive FarmTask where
  | producingOrHarvesting
  | handlingRawCommodity (ownShareBps : Nat)
  | incidentalTrees (milling : Bool)
  | managementOrMaintenance
  | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive FarmUser where
  | operator | thirdParty | applicatorBuyingFuel (aerial : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

structure CropUse where
  onUSFarm : Bool
  directFlightToUSFarms : Bool
  inBusiness : Bool
  task : FarmTask
  user : FarmUser
  -- The operator is treated as purchaser when an outside harvester buys fuel.
  claimantIsOwnerTenantOrOperator : Bool
  deriving Repr, ToJson, FromJson

def farmPlace (x : CropUse) :=
  x.onUSFarm || (x.directFlightToUSFarms && x.user == .applicatorBuyingFuel true)
def farmTaskTest (x : CropUse) :=
  let farmer := x.user == .operator && x.claimantIsOwnerTenantOrOperator
  match x.task with
  | .producingOrHarvesting =>
    match x.user with
    | .operator | .thirdParty => x.claimantIsOwnerTenantOrOperator
    | .applicatorBuyingFuel _ => !x.claimantIsOwnerTenantOrOperator
  | .handlingRawCommodity n => farmer && n > 5000 && n ≤ 10000
  | .incidentalTrees milling => farmer && !milling
  | .managementOrMaintenance => farmer
  | .other => false
def agriculturalFuel (x : CropUse) := x.inBusiness && farmPlace x && farmTaskTest x

structure BusService where
  schoolStudentsOrEmployees : Bool
  paidOpenToPublic : Bool
  scheduled : Bool
  regularRoutes : Bool
  adultSeatsExcludingDriver : Nat
  intracity : Bool
  stateLocalContractOrSubsidyAboveNominal : Bool
  deriving Repr, ToJson, FromJson

def eligibleBus (b : BusService) :=
  b.schoolStudentsOrEmployees ||
    (b.paidOpenToPublic && (b.scheduled || b.regularRoutes || b.adultSeatsExcludingDriver ≥ 20))
def localBus (b : BusService) :=
  b.intracity && b.paidOpenToPublic && b.scheduled && b.regularRoutes &&
    b.adultSeatsExcludingDriver ≥ 20 && b.stateLocalContractOrSubsidyAboveNominal
def reducedBus (b : BusService) :=
  eligibleBus b && !b.schoolStudentsOrEmployees && !localBus b

structure MobileTool where
  permanentNontransportMachine : Bool
  solelyCarriageAndMount : Bool
  otherLoadsNeedStructuralChange : Bool
  countedHighwayMiles : Nat
  deriving Repr, ToJson, FromJson
def purposeBuilt (t : MobileTool) :=
  t.permanentNontransportMachine && t.solelyCarriageAndMount && t.otherLoadsNeedStructuralChange
def mobileExempt (t : MobileTool) := purposeBuilt t && t.countedHighwayMiles < 7500

inductive OffRoadWork where
  | ordinary (businessOr212 registeredOrRequired usHighwayUse : Bool)
  | motorboat (fisheriesOrWhaling : Bool)
  | machinery (t : MobileTool)
  deriving Repr, ToJson, FromJson
def offRoadAllowed : OffRoadWork → Bool
  | .ordinary trade road government => trade && !road && !government
  | .motorboat b => b
  | .machinery t => mobileExempt t

inductive AircraftUse where
  | commercial | businessNoncommercial4081 | noncommercial4041
  | exemptForeignTradeOrOther
  deriving Repr, DecidableEq, ToJson, FromJson

inductive FuelUseClass where
  | gasFarm (f : CropUse)
  | gasOffroad (f : OffRoadWork)
  | gasBus (b : BusService)
  | gasSale4221 (paragraph : Nat)
  | aviationGas (commercial : Bool)
  | trainGas (trainRate : Nat)
  | taxed4041ChangedUseOrResold (hypotheticalUseRate : Nat)
  | busOther4041or4081 (b : BusService)
  | farm4041 (f : CropUse)
  | museumOrSpecial4041l (museum : Bool)
  | blendstockNeverUsedForFuel (diesel : Bool)
  | exemptDieselOrKerosene (solelyMobileTool : Bool)
  | dieselTrain (trainRate : Nat)
  | aircraftKerosene (flight : AircraftUse)
  | governmentDieselOrKerosene
  | blockedPumpKerosene
  | extremeColdHeatingMix
  | qualifiedWaterEmulsion (incentiveRate : Nat)
  deriving Repr, ToJson, FromJson

def recoveryProvision : FuelUseClass → Nat
  | .gasFarm _ => 6420
  | .gasOffroad _ | .gasBus _ | .gasSale4221 _ | .aviationGas _ | .trainGas _ => 6421
  | _ => 6427

inductive PayeeRole where
  | statutoryUser | registeredVendor | cardIssuer
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One verified homogeneous fuel lot. All amounts and rates are
    in mills ($0.001). Tax rates are actual amounts imposed, including
    any tank charge. Separate qualifying use from prior payments. -/
structure FuelReimbursement where
  invoiceIndex : Nat
  useOrSaleDate : Date
  fuelUse : FuelUseClass
  kerosene : Bool
  quantity : Nat
  grossRateMills : Nat
  tankRateMills : Nat
  tank : TankException
  refundedOtherwiseMills : Nat
  waiverAssignsVendor : Bool
  vendorRegistered4101 : Bool
  vendor6416a1ABD : Bool
  governmentCard : Bool
  issuerQualifies6416a4B : Bool
  claimant : PayeeRole
  statutoryUsePurchaserTaxRateAndProofConfirmed : Bool
  deriving Repr, ToJson, FromJson

def payeeOnFuel (x : FuelReimbursement) : PayeeRole :=
  let waiver := if x.waiverAssignsVendor then PayeeRole.registeredVendor else .statutoryUser
  match x.fuelUse with
  | .governmentDieselOrKerosene =>
    if x.governmentCard then
      if x.issuerQualifies6416a4B then .cardIssuer else .statutoryUser
    else .registeredVendor
  | .busOther4041or4081 b => if reducedBus b then waiver else .statutoryUser
  | .aircraftKerosene .commercial | .aircraftKerosene .exemptForeignTradeOrOther => waiver
  | .aircraftKerosene _ | .blockedPumpKerosene | .extremeColdHeatingMix => .registeredVendor
  | _ => .statutoryUser

def payeeConfirmed (x : FuelReimbursement) :=
  payeeOnFuel x == x.claimant &&
    (x.claimant != .registeredVendor || (x.vendorRegistered4101 && x.vendor6416a1ABD))

def refundableRate (x : FuelReimbursement) :=
  let r := x.grossRateMills
  let tank := x.tankRateMills
  let base := if tankCategory x.tank == 0 then r-tank else r
  match x.fuelUse with
  | .gasFarm f | .farm4041 f => if agriculturalFuel f then base else 0
  | .gasOffroad f => if offRoadAllowed f then base else 0
  | .gasBus b => if eligibleBus b then base else 0
  | .gasSale4221 p => if 2 ≤ p && p ≤ 6 then base else 0
  | .aviationGas commercial => if commercial then r-tank-43 else 0
  | .trainGas smaller | .dieselTrain smaller => r-tank-smaller
  | .taxed4041ChangedUseOrResold due | .qualifiedWaterEmulsion due => min base (r-due)
  | .busOther4041or4081 b =>
    if !eligibleBus b then 0 else if reducedBus b then min base (r-74) else base
  | .aircraftKerosene .commercial => r-tank-43
  | .aircraftKerosene .businessNoncommercial4081 => r-tank-218
  | .aircraftKerosene .noncommercial4041 => 0
  | _ => base

def refundMills (x : FuelReimbursement) :=
  if payeeConfirmed x then refundableRate x*x.quantity-x.refundedOtherwiseMills else 0

def refundKnown (x : FuelReimbursement) :=
  let fuel := match x.fuelUse with
    | .blockedPumpKerosene | .extremeColdHeatingMix | .aircraftKerosene _ => x.kerosene
    | .gasFarm _ | .gasOffroad _ | .gasBus _ | .gasSale4221 _ | .aviationGas _ | .trainGas _
    | .dieselTrain _ | .qualifiedWaterEmulsion _ => !x.kerosene
    | _ => true
  x.statutoryUsePurchaserTaxRateAndProofConfirmed && fuel && x.useOrSaleDate.valid2025 &&
    x.tankRateMills ≤ x.grossRateMills && tankCategory x.tank != 4 &&
    x.refundedOtherwiseMills ≤ x.quantity*x.grossRateMills

def highwayTool (miles : Nat) := MobileTool.mk true true true miles
def busCarriage (seats : Nat) := BusService.mk false true false false seats false false
def ordinaryFill (k : FuelUseClass) (index gallons rate : Nat) : FuelReimbursement :=
  ⟨index,⟨2025,3,11⟩,k,false,gallons,rate,1,.ordinary,0,false,false,false,false,false,.statutoryUser,true⟩
def cropCare (ownShare : Nat) : CropUse :=
  ⟨true,false,true,.handlingRawCommodity ownShare,.operator,true⟩

theorem equipment_and_seat_boundaries :
    let rate := fun c => refundableRate (ordinaryFill c 0 1 244)
    rate (.busOther4041or4081 (busCarriage 19)) = 0 ∧
    rate (.busOther4041or4081 (busCarriage 20)) = 170 ∧
    rate (.busOther4041or4081 {busCarriage 19 with schoolStudentsOrEmployees := true}) = 243 ∧
    mobileExempt (highwayTool 7499) ∧ !mobileExempt (highwayTool 7500) ∧
    !agriculturalFuel (cropCare 5000) ∧ agriculturalFuel (cropCare 5001) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
