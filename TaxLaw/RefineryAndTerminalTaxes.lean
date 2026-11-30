import TaxLaw.DatedCaliforniaFuelRates
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure TaxableFuelMove where
  day : Date
  product : ExciseLiquid
  milliGallons : Nat
  -- In blendedByMaker the previously taxed amount is also in thousandths of a gallon.
  movement : FuelSale.Movement
  deriving Repr, ToJson, FromJson
def additionalFuelVolume (q : TaxableFuelMove) : Nat :=
  let (who,v) := FuelSale.quantity q.milliGallons q.movement
  if who == FuelSale.Payer.holder then 0 else v
def bulkFuelMove : FuelSale.Movement → Bool
  | .refinery _ bulk .. | .entry _ bulk .. => bulk | _ => false
def taxableBulkRefinery : FuelSale.Movement → Bool
  | .refinery here bulk refiner owner _ => here && bulk && (!refiner || !owner)
  | _ => false
def fuelMovementRows (src : String) (q : TaxableFuelMove) : Plan FuelEffect :=
  let volume := additionalFuelVolume q
  let matched := (q.product == .diesel) == (src == "60052")
  let active := matched && volume > 0
  let who := (FuelSale.quantity q.milliGallons q.movement).1
  let refinery := active && who == .refiner
  let rack := match q.movement with | .refinery _ _ _ _ atRack => atRack | _ => false
  let entry := active && who == .enterer
  let blender := matched && (match q.movement with | .blendedByMaker here _ => here | _ => false)
  ⟨src,[
    fuelTaxRow active volume (standardFuelRate q.product q.day),
    fuelVolumeRow refinery "Taxable California refinery removal." volume,
    fuelTerm (refinery && taxableBulkRefinery q.movement) "Bulk removal with unqualified refiner or owner immediately before removal.",
    fuelTerm (refinery && rack) "Fuel removed at the refinery rack.",
    fuelVolumeRow entry "Taxable California entry for sale, consumption, use or warehousing." volume,
    fuelTerm (entry && bulkFuelMove q.movement) "Bulk entry by unqualified enterer.",
    fuelTerm (entry && !bulkFuelMove q.movement) "Entry outside bulk transfer.",
    fuelVolumeRow (active && who == .sellerOrRemover) "Unlicensed or unregistered purchaser and no prior taxable removal, entry or sale." volume,
    fuelVolumeRow blender "Taxable California blended fuel removed or sold by the maker after subtracting previously taxed fuel." volume]⟩
def taxedMoveExample (diesel : Bool) : TaxableFuelMove :=
  ⟨⟨2025,7,1⟩,if diesel then .diesel else .motor,250000,.blendedByMaker true 200000⟩
theorem fuel_moves_exclude_prior_base :
    let q := taxedMoveExample true
    additionalFuelVolume q = 50000 ∧
    additionalFuelVolume {q with movement := .refinery true true true true false} = 0 ∧
    additionalFuelVolume {q with movement := .refinery true true true true true} = 250000 ∧
    additionalFuelVolume {q with movement := .unregistered true true} = 0 ∧
    additionalFuelVolume {q with movement := .terminal true true} = 0 := by decide +kernel

structure TerminalAssessment where
  removal : FuelSale.Terminal
  aviationGasoline : Bool
  extraMilliGallons : Nat
  deriving Repr, ToJson, FromJson
def atRackRows (src : String) (diesel protection : Bool) (q : TerminalAssessment) : Plan FuelEffect :=
  let t := q.removal
  let matched := diesel == t.diesel && !(diesel && q.aviationGasoline)
  let active := matched && t.taxedCAAtRack
  let joint := matched && FuelSale.together t
  let safe := FuelSale.protectedAtRack t
  let product := if diesel then ExciseLiquid.diesel else if q.aviationGasoline then .aviation else .motor
  let duty := fuelTerm joint "Terminal operator jointly and severally liable on the position holder's tax." ++
    fuelTaxRow joint (1000*t.gallons+q.extraMilliGallons) (standardFuelRate product t.removal)
  ⟨src,if protection then [
    fuelTerm (active && safe) (if diesel then "No operator liability under section 60059." else "No operator liability under section 7370.") ++
      fuelTerm (active && FuelSale.falseDocs t) "Check separate shipping-document liability under section 60062.",
    fuelTerm (active && t.operatorLicensed) (if diesel then "Diesel fuel registrant." else "Licensed supplier."),
    fuelTerm (active && t.irsUnexpired) "Unexpired IRS-required position holder notification certificate at removal.",
    fuelTerm (active && !t.reasonToDoubt) "No reason to believe certificate information is false at removal."]
    else [duty,
      fuelTerm (active && t.positionHeldByOtherUnlicensed) "A different person without the required registration or license holds the position.",
      fuelTerm (active && !safe) "The operator did not meet all requirements for certificate protection."]⟩
def terminalTaxExample (diesel protection : Bool) : TerminalAssessment :=
  ⟨{FuelSale.shipment false protection with diesel := diesel},false,250⟩
theorem terminal_protection_requires_all :
    let q := (terminalTaxExample true true).removal
    !FuelSale.together q ∧ FuelSale.together {q with reasonToDoubt := true} ∧
    FuelSale.together {q with operatorLicensed := false} ∧ FuelSale.together {q with irsUnexpired := false} := by decide +kernel

structure RackPayment where
  refinerOrPositionHolderOwesForRackRemoval : Bool
  receiverPays : Bool
  taxMicroDollars : Nat
  tenderMicroDollars : Nat
  finallyPaidAndCredited : Bool
  irsAuthorizesTwoPartyExchange : Bool
  irsAuthorizesSimilarArrangement : Bool
  anotherPersonPrimarilyLiableUnderIRSApproach : Bool
  boardElectsIRSApproach : Bool
  deriving Repr, ToJson, FromJson
def acceptReceiverPayment (q : RackPayment) :=
  q.refinerOrPositionHolderOwesForRackRemoval && q.receiverPays && q.taxMicroDollars == q.tenderMicroDollars &&
    (q.irsAuthorizesTwoPartyExchange || q.irsAuthorizesSimilarArrangement)
def primaryRackParty (q : RackPayment) :=
  FuelSale.paymentByOther q.finallyPaidAndCredited q.irsAuthorizesTwoPartyExchange
    q.anotherPersonPrimarilyLiableUnderIRSApproach q.boardElectsIRSApproach
def exchangeLiabilityRows (src : String) (q : RackPayment) : Plan Effect :=
  let party := primaryRackParty q
  ⟨src,[
    directRow (acceptReceiverPayment q) "May accept the receiver's payment on behalf of the refiner or position holder.",
    directRow q.refinerOrPositionHolderOwesForRackRemoval
      (if party == "satisfied" then "Payment is final and credited to the responsible account."
       else if party == "other" then "Board may shift primary tax liability to the other liable party under the IRS approach."
       else "Refiner or position holder retains primary liability including penalties and interest until final credited payment."),
    directRow true "The board may adopt implementing regulations."]⟩
def exchangePayCase : RackPayment := ⟨true,true,8500000,8500000,false,false,true,true,true⟩
theorem similar_arrangement_does_not_shift :
    acceptReceiverPayment exchangePayCase ∧ primaryRackParty exchangePayCase = "refinerOrPositionHolder" ∧
    primaryRackParty {exchangePayCase with irsAuthorizesTwoPartyExchange := true} = "other" := by decide +kernel

inductive SupplierReceipt where
  | atTerminal | imported | refinedStoredForRemoval | blendedOrConverted | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure LostInventory where
  receipt : SupplierReceipt
  inCalifornia : Bool
  noLongerInSupplierPossession : Bool
  contraryEstablished : Bool
  ordinaryCareProvedToBoard : Bool
  baileeConsigneeEmployeeOrAgent : Bool
  ownUseConversionCausedSaleOrRemovalProvedToBoard : Bool
  otherPersonKnowinglyReceived : Bool
  deriving Repr, ToJson, FromJson
def stockPresumedDisposition (q : LostInventory) :=
  FuelSale.missing (q.receipt != .other && q.inCalifornia && q.noLongerInSupplierPossession)
    q.contraryEstablished q.ordinaryCareProvedToBoard
    (q.baileeConsigneeEmployeeOrAgent && q.ownUseConversionCausedSaleOrRemovalProvedToBoard)
    q.otherPersonKnowinglyReceived
def missingStockRows (src : String) (q : LostInventory) : Plan Effect :=
  let r := stockPresumedDisposition q
  ⟨src,[
    directRow r.1 "Presume that the supplier sold or removed the missing fuel.",
    directRow r.2.1 "The entrustment and conversion exception displaces the presumption.",
    directRow q.ordinaryCareProvedToBoard "Supplier proved ordinary care in entrusting possession or control.",
    directRow (q.baileeConsigneeEmployeeOrAgent && q.ownUseConversionCausedSaleOrRemovalProvedToBoard)
      "Proved sale or removal caused by the entrusted person's own-use conversion.",
    directRow r.2.1 ("Converter owes the tax and is a supplier for " ++
      (if src == "7373" then "Chapters 5 and 6." else "Chapters 6 and 7.")) ++
      directRow r.2.2 "The knowing recipient also owes the tax and is treated as a supplier for those chapters."]⟩
def lostInventoryCase : LostInventory := ⟨.imported,true,true,false,true,true,true,true⟩
theorem knowing_recipient_requires_conversion :
    stockPresumedDisposition lostInventoryCase = (false,true,true) ∧
    stockPresumedDisposition {lostInventoryCase with ordinaryCareProvedToBoard := false} = (true,false,false) ∧
    stockPresumedDisposition {lostInventoryCase with otherPersonKnowinglyReceived := false} = (false,true,false) := by decide +kernel
end TaxLaw.StateProcedureLaw
