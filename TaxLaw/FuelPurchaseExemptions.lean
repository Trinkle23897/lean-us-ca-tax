import TaxLaw.RefineryAndTerminalTaxes
import TaxLaw.ExemptTransitOperations
import TaxLaw.HighwayFuelMovements
import TaxLaw.ExemptSupply
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure MotorFuelCard where
  effective : Date
  replaced : Option Date
  useDay : Date
  authorizedToBindBuyer : Bool
  sworn : Bool
  informationChanged : Bool
  prescribedForm : Bool
  statesNoFinishedGasoline : Bool
  statesTrainOrOtherOffHighwayUse : Bool
  deriving Repr, ToJson, FromJson
def fuelCardExpires (q : MotorFuelCard) := ExciseReimbursement.expiration q.effective q.replaced
def hasMotorCard (blend : Bool) (q : MotorFuelCard) :=
  q.effective.valid && q.useDay.valid && q.effective.stamp ≤ q.useDay.stamp &&
    q.replaced.all (fun d => d.valid && q.useDay.stamp < d.stamp) &&
    q.authorizedToBindBuyer && q.sworn && !q.informationChanged && q.prescribedForm &&
    if blend then q.statesNoFinishedGasoline && q.useDay.stamp < (fuelCardExpires q).stamp
    else q.statesTrainOrOtherOffHighwayUse
def purchaseCardRows (src : String) (q : MotorFuelCard) : Plan Effect :=
  let blend := src == "7402"
  let validDates := q.effective.valid && q.replaced.all (fun d => d.valid && d.stamp ≥ q.effective.stamp)
  let first := directRow true "Use a statement signed under penalty of perjury by a person authorized to bind the buyer. Ordinary business records may include it." ++
    directRow q.informationChanged "Provide a new certificate for any changed information." ++
    directRow (hasMotorCard blend q) "Certificate meets the specified conditions." ++
    [clause (blend && validDates) False (.deadline (fuelCardExpires q))]
  let dates := if blend then [
    [clause validDates False (Effect.deadline (Procedure.months q.effective 12))],
    [clause (validDates && q.replaced.isSome) False (.deadline (q.replaced.getD q.effective))]] else []
  let endUse := if blend then "State that the blendstock will not make finished gasoline, using the prescribed form."
    else "Specify use in a motor-fuel-powered train or other off-highway use, in the prescribed form."
  ⟨src,[first] ++ dates ++ [directRow true endUse]⟩
def purchaseCardExample (blend : Bool) : MotorFuelCard :=
  ⟨⟨2024,7,1⟩,none,⟨2025,6,30⟩,true,true,false,true,blend,!blend⟩
theorem blend_certificate_expiry :
    hasMotorCard true (purchaseCardExample true) ∧
    !hasMotorCard true {purchaseCardExample true with useDay := ⟨2025,7,1⟩} ∧
    hasMotorCard false {purchaseCardExample false with useDay := ⟨2025,7,1⟩} ∧
    !hasMotorCard true {purchaseCardExample true with replaced := some ⟨2025,6,30⟩} := by decide +kernel

inductive FuelExportMode where
  | supplierFacilities
  | carrier (transportsOthersGoodsForPay : Bool)
  | customsBroker
  | forwardingAgent (preparesOrArrangesShipmentsForBusiness : Bool)
  | vessel (clearsCaliforniaForOutOfState actualExportOnVessel : Bool)
  | other
  deriving Repr, ToJson, FromJson
def exportRoute : FuelExportMode → Nat
  | .supplierFacilities => 1 | .carrier true | .customsBroker | .forwardingAgent true => 2
  | .vessel true true => 3 | _ => 0
inductive DieselTankUse where
  | farm (onFarm forFarming : Bool)
  | bus (activity : TransitUse)
  | highwayVehicleOffRoad
  | government (state subdivision onlyExemptBus ownedAndOperated : Bool)
  | federal
  | other
  deriving Repr, ToJson, FromJson
def tankExemption (day : Date) : DieselTankUse → FuelSale.EndUse
  | .farm true true => .farm
  | .bus activity => if transitExempt false {activity with day} then .bus else .other
  | .highwayVehicleOffRoad => .offRoad
  | .government state sub onlyBus owned =>
    if owned && FuelSale.govQualifies state sub onlyBus then .governmentOwnedOperated else .other
  | .federal => .us
  | _ => .other
inductive SpecificFuelGround where
  | dyed (registration removalFromTerminal approval epaDye irsDye irsMarking : Bool)
  | bulk (entryOrTerminalOrRefineryRemoval bulkToRefineryOrTerminal allPersonsQualified : Bool)
  | rail (fromApprovedRefineryByRail receivedAtApprovedTerminal sameQualifiedOperator
      servedByNonCrudePipeline servedByVessel : Bool)
  | exportContract (supplier requiredOutside actuallyShipped : Bool) (mode : FuelExportMode)
  | consular (officialOrEmployee certifiedStateDepartmentCard noCaliforniaPrivateGain
      useInStateDepartmentVehicle treaty reciprocal : Bool)
  | armedForces (soldForShipsAircraftOrUseOutsideState : Bool)
  | federalSupplier (soldToUSInstrumentalityBySupplier : Bool)
  | train (saleBySupplierToTrainOperator trainOrOffHighway retainedDieselCertificate60106 : Bool)
      (retainedMotorCard : Option MotorFuelCard)
  | blendIndustrial (pipelineOrVesselRemoval licensedIndustrialBuyer : Bool)
  | blendEntryOrRemoval (supplierLicensed atApprovedRefineryOrTerminal connectedSale
      makesFinishedGasoline reasonToDoubt : Bool) (heldCard : Option MotorFuelCard)
  | blendResale (originalExemption8or9 reasonToDoubt : Bool) (heldCard : Option MotorFuelCard)
  deriving Repr, ToJson, FromJson
def unexpiredBuyerCard (blend doubt : Bool) (day : Date) (card : Option MotorFuelCard) :=
  !doubt && card.any (fun q => hasMotorCard blend {q with useDay := day})
def translatedGround (diesel : Bool) (day : Date) : SpecificFuelGround → FuelSale.Reason
  | .dyed reg terminal approved epa irs marked => .dyedTransaction reg terminal approved (epa && irs && marked)
  | .bulk relevant dest all => .registeredBulkEntryOrRemoval (relevant && dest) all
  | .rail approved received same pipeline vessel => .byRail (approved && received) same (!pipeline && !vessel)
  | .exportContract supplier required shipped route => .exportSale (supplier && required) shipped (exportRoute route > 0)
  | .consular person card privateBar vehicle treaty reciprocal =>
      .consular (person && card) vehicle privateBar treaty reciprocal
  | .armedForces true => .armedForcesShipsAircraftOrOutside
  | .federalSupplier true => .federalSupplierSale
  | .train supplier qualifying dieselCard motorCard =>
      .toTrainOperator supplier qualifying (if diesel then dieselCard else unexpiredBuyerCard false false day motorCard)
  | .blendIndustrial removed licensed => .blendToIndustry removed licensed
  | .blendEntryOrRemoval licensed approved sold finishes doubt card =>
      .entryOrRemovalOfBlendstock licensed approved sold (!finishes) (unexpiredBuyerCard true doubt day card)
  | .blendResale prior doubt card => .resaleBlendstock prior (unexpiredBuyerCard true doubt day card)
  | _ => .none
inductive FuelTransaction where
  | ordinary (move : TaxableFuelMove)
  | backup (delivery : FuelDelivery) (use : DieselTankUse)
  deriving Repr, ToJson, FromJson
def fuelProduct : FuelTransaction → ExciseLiquid
  | .ordinary q => q.product | .backup q _ => q.product
def fuelDay : FuelTransaction → Date
  | .ordinary q => q.day | .backup q _ => q.day
def tankCategory : FuelTransaction → FuelSale.EndUse
  | .ordinary _ => .other
  | .backup d category =>
    if d.product == .diesel && d.deliveredOrCausedTankDeliveryToMatchingHighwayVehicle
    then tankExemption d.day category else .other
def grossFuelVolume : FuelTransaction → Nat
  | .ordinary q => (FuelSale.quantity q.milliGallons q.movement).2
  | .backup q _ => if backupApplies q then q.milliGallons else 0
def independentRefundedSale : FuelTransaction → Bool
  | .backup q _ => q.sold && q.matchingFuelRefundAllowed | _ => false
structure ExciseFuelEvent where
  transaction : FuelTransaction
  grounds : List SpecificFuelGround
  deriving Repr, ToJson, FromJson
def permitsBulkRelief : FuelSale.Movement → Bool
  | .terminal here _ => here
  | .refinery here bulk refiner owner _ => here && bulk && refiner && owner
  | .entry purpose bulk enterer => purpose && bulk && enterer
  | _ => false
def qualifiedSupplierMovement : FuelSale.Movement → Bool
  | .terminal here _ => here
  | .refinery here _ refiner .. => here && refiner
  | .entry purpose _ enterer => purpose && enterer
  | _ => false
def transferGroundAvailable (e : FuelTransaction) (g : SpecificFuelGround) : Bool :=
  match e with
  | .ordinary q => match g with
      | .bulk .. => permitsBulkRelief q.movement
      | .rail .. => match q.movement with | .refinery here _ qualified .. => here && qualified | _ => false
      | .dyed _ _ approved .. => match q.movement with
          | .terminal .. => approved
          | .refinery .. | .entry .. => qualifiedSupplierMovement q.movement
          | _ => true
      | .blendEntryOrRemoval .. => q.product == .motor && qualifiedSupplierMovement q.movement
      | .blendIndustrial .. | .blendResale .. => q.product == .motor
      | _ => true
  | .backup b _ => b.sold && match g with
      | .exportContract .. | .consular .. | .armedForces .. | .federalSupplier .. | .train .. => true
      | .dyed .. => b.containsDyeAsDiesel
      | .blendResale .. => b.product == .motor
      | _ => false
def qualifyingGround (e : FuelTransaction) (g : SpecificFuelGround) :=
  let diesel := fuelProduct e == .diesel
  transferGroundAvailable e g && FuelSale.eligible diesel (translatedGround diesel (fuelDay e) g)
-- A refunded-fuel sale and a tank delivery can be independent triggers.
def fuelTriggerSurvives (x : ExciseFuelEvent) : Bool :=
  let transfer := x.grounds.any (qualifyingGround x.transaction)
  match x.transaction with
  | .ordinary _ => !transfer
  | .backup q _ =>
    let backup := FuelSale.backup (q.product == .diesel) (deliveryTerms q)
    let exemption := FuelSale.exemptDelivery (tankCategory x.transaction)
    (backup.1 && !exemption) || (backup.2.1 && !transfer)
def taxableFuelAfterExemptions (x : ExciseFuelEvent) :=
  if fuelTriggerSurvives x then grossFuelVolume x.transaction else 0
theorem exemption_cannot_raise_volume (x : ExciseFuelEvent) :
    taxableFuelAfterExemptions x ≤ grossFuelVolume x.transaction := by
  unfold taxableFuelAfterExemptions
  split <;> omega
theorem tank_and_refund_cover_all_backup_events (diesel : Bool) (b : FuelSale.Backup) :
    let t := FuelSale.backup diesel b
    (t.1 || t.2.1) = FuelSale.anyBackup diesel b := by
  unfold FuelSale.anyBackup FuelSale.backup
  cases b.highwayTankDelivery <;> cases b.sale <;> cases b.refundAllowed <;> simp
theorem dyed_rack_removal_requires_approval :
    let e := FuelTransaction.ordinary {taxedMoveExample true with movement := .terminal true true}
    !qualifyingGround e (.dyed true false false true true true) ∧
    qualifyingGround e (.dyed true true true true true true) ∧
    !qualifyingGround e (.rail true true true false false) := by decide +kernel
end TaxLaw.StateProcedureLaw
