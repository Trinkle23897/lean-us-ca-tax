import TaxLaw.MobileCapitalSales
import TaxLaw.InternationalFlightFuel
import TaxLaw.SpecifiedExemptionCertificates

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
def fuelNumberRow (number returnsRequired : Bool) :=
  regionalRow number "Register for fuel exemption number. Parts 1, 1.5 and 1.6 apply." ++
    regionalRow returnsRequired "File prescribed returns."
def carrierProofRow (recordsDue mayRevoke : Bool) :=
  regionalRow recordsDue "Produce logs, manifests or other records of qualifying transport and amount." ++
    regionalRow mayRevoke "Fuel number may be revoked."
def internationalFuelRows (src : String) (p : AirDelivery) : Plan RegionalEffect :=
  let ok := validFlight p
  let a := airlineAssessment p
  let number := ok && a.fuelNumberRequiredAndBoardMayRequireSecurity
  ⟨src,[retailExempt (ok && a.purchaseExempt) ++ seek (!ok) "Check delivery and diversion dates.",
    retailCriterion (airPaper p) ++ regionalRow (ok && a.sellerRelieved) "Good-faith seller relieved from sales tax.",
    retailCriterion (p.directlyIntoAircraftForConsumptionOrShipment && !p.purchaserOrThirdPartyStorage && p.finalDestinationOutsideUS),
    retailCriterion p.finalDestinationOutsideUS,
    fuelNumberRow number (ok && a.boardPrescribedReturnsRequired),
    carrierProofRow (ok && a.recordsDue) (ok && a.boardMayRevokeFuelNumber),
    regionalRow number "Section 6701 security may be required.",
    deemedSaleAtCost (ok && a.eventOfDeemedRetailSale.isSome)
      (p.firstDiversionOrFailureToDocumentInternationalUse.getD p.date) a.deemedGrossReceipts,
    regionalRow (!p.federalSuppliesExemption1309StillOperative) "Section repealed on repeal of 19 USC §1309 exemption."]⟩

inductive PortActivity where
  | cargoOrPassengerTransfer | containerChange | fuelTransfer | dockingCharge | panamaCanalEntryInTransitOnly | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure CarrierStop where
  outsideStateOnCarrierBusiness : Bool
  activity : PortActivity
  costOfLotConsumedInCarrierBusinessAfterStop : Nat
  deriving Repr, ToJson, FromJson
def firstBusinessPort (chronological : List CarrierStop) :=
  chronological.find? (fun p => p.outsideStateOnCarrierBusiness && p.activity != .other)
inductive CarrierLot where
  | nonFuel (commonCarrier sellerViaCarrierBillOfLading deliveredOutOfStateForCarrierBusiness : Bool)
  | foreignAirNonAircraftFuelNonPetroleum (airCarrier40102 ownFacilitiesToForeignDestinationForCarrierBusiness : Bool)
  | marineFuel (waterCommonCarrierOrInterstateForeignVesselForHire directlyIntoShipForUseOutsideWithoutStorage : Bool)
      (itinerary : List CarrierStop) (claimedFuelCost : Nat)
  deriving Repr, ToJson, FromJson
structure CarrierSale where
  sold : Date
  lot : CarrierLot
  price : Nat
  writtenPrescribedCertificateWithRequiredContents : Bool
  sellerGoodFaith : Bool
  validPermitOrFuelNumberOnCertificate : Bool
  sellerPermitRequired : Bool
  departmentDirectedReturn : Bool
  requestedRecords : Bool
  failedToProduce : Bool
  firstDiversionOrDocumentationFailure : Option Date
  affectedExemptCost : Nat
  deriving Repr, ToJson, FromJson
def marinePrice (p : CarrierLot) : Option Nat :=
  match p with
  | .marineFuel _ _ route _ => (firstBusinessPort route).map (·.costOfLotConsumedInCarrierBusinessAfterStop)
  | _ => none
def carrierCargo (q : CarrierSale) : Shops.Cargo :=
  let lot := match q.lot with
    | .nonFuel a b c => Shops.Carrier.commonNonFuel (a && b && c)
    | .foreignAirNonAircraftFuelNonPetroleum a b => .foreignAirNonAircraftFuelAndNonPetroleum (a && b)
    | .marineFuel a b _ c => .waterFuel (a && b) c
  ⟨lot,q.price,q.writtenPrescribedCertificateWithRequiredContents,q.validPermitOrFuelNumberOnCertificate,
   false,q.sellerGoodFaith,q.firstDiversionOrDocumentationFailure.isNone⟩
def carrierEdition (later : Bool) (q : CarrierSale) :=
  q.sold.valid && q.sold.stamp ≥ 20231008 && later == decide (q.sold.year ≥ 2029)
def carrierLotAmounts (later : Bool) (q : CarrierSale) : Option (Nat × Nat) := do
  let offered := Shops.offered (carrierCargo q) later
  guard (carrierEdition later q && q.affectedExemptCost ≤ offered &&
    q.firstDiversionOrDocumentationFailure.all (fun d => d.valid && q.sold.stamp ≤ d.stamp) &&
    (q.affectedExemptCost == 0 || q.firstDiversionOrDocumentationFailure.isSome))
  if let .marineFuel _ _ _ claimed := q.lot then
    guard (claimed ≤ q.price && (marinePrice q.lot).all (· ≤ q.price))
  return (offered,q.affectedExemptCost)
def carrierPropertyRows (src : String) (later : Bool) (q : CarrierSale) : Plan RegionalEffect :=
  let a := carrierLotAmounts later q
  let (claimed,back) := a.getD (0,0)
  let common := q.lot matches .nonFuel ..
  let foreign := q.lot matches .foreignAirNonAircraftFuelNonPetroleum true _
  let wet := !later && (q.lot matches .marineFuel true ..)
  let r := fun b => regionalRow (carrierEdition later q && b)
  let cert := q.writtenPrescribedCertificateWithRequiredContents
  let certRow := fun b => r (b && cert && q.sellerGoodFaith) "Certificate protects seller in good faith."
  let deduct := fun b => r (b && claimed > 0) "Initial excluded sales receipts subject to carrier substantiation." ++
    regionalAmount (b && claimed > 0) claimed
  let base := [deduct common ++ seek a.isNone "Check version, dates and claimed and diverted costs.",
    deduct foreign ++ certRow foreign ++ r foreign "Air carrier keeps documentary proof in this state." ++
      r (foreign && !cert && q.requestedRecords) "Allow seller reasonable time to request missing certificate."]
  let bus := regionalRow true "Water carriers include vessels transporting for hire in interstate or foreign commerce."
  let air := retailCriterion foreign
  let restore := deemedSaleAtCost (back > 0) (q.firstDiversionOrDocumentationFailure.getD q.sold) back ++
    seek (claimed > 0 && q.firstDiversionOrDocumentationFailure.isSome && back == 0) "Identify affected exempt purchases."
  let day := startsOn true ⟨2029,1,1⟩
  if later then ⟨src,base ++ [bus,air,restore,day]⟩
  else
    let claim := wet && carrierEdition later q && (q.lot matches .marineFuel _ _ _ (_+1))
    let register := claim && !q.sellerPermitRequired
    let due := claim && q.requestedRecords
    let port := marinePrice q.lot
    let say := regionalRow true
    ⟨src,base ++ [deduct wet ++ certRow (wet && q.validPermitOrFuelNumberOnCertificate),
      regionalRow (wet && port.isSome) "Documented carrier consumption after first qualifying destination." ++
        regionalAmount (wet && port.isSome) (port.getD 0) ++ seek (claimed > 0 && wet && (port.getD 0) < claimed-back)
          "Document first qualifying destination and reconcile cost of diverted or unsupported claims.",
      bus,air,retailCriterion (q.lot matches .marineFuel _ true ..),
      fuelNumberRow register (register && (q.departmentDirectedReturn || back > 0)),
      carrierProofRow due (due && q.failedToProduce),r register "Section 6701 security may be required.",restore,
      say "Section 41 findings.",say "Preserve state fueling activity and first substantial use policy.",
      say "Use maritime performance indicators.",say "Average monthly prices at all Pacific ports.",
      say "Average monthly prices at California ports.",say "California port deliveries.",
      say "LAO analysis and Government Code §9795 report to Legislature." ++ dueOn true ⟨2026,1,1⟩,
      say "Repeal." ++ day]⟩

def bunkersInTransit : CarrierSale :=
  ⟨⟨2028,3,1⟩,.marineFuel true true
    [⟨false,.dockingCharge,9500⟩,⟨true,.other,8000⟩,⟨true,.panamaCanalEntryInTransitOnly,7000⟩] 8000,
    10000,true,true,true,false,false,true,false,some ⟨2028,4,1⟩,1000⟩
def foreignFreight : CarrierSale :=
  ⟨⟨2029,1,1⟩,.foreignAirNonAircraftFuelNonPetroleum true true,50000,true,true,false,false,false,false,false,none,0⟩
theorem carrier_fuel_and_first_port :
    (airlineAssessment (refuelPlane true)).deemedGrossReceipts = 1000000 ∧
    marinePrice bunkersInTransit.lot = some 7000 ∧
    carrierLotAmounts false bunkersInTransit = some (8000,1000) ∧
    carrierLotAmounts true {foreignFreight with lot := bunkersInTransit.lot,validPermitOrFuelNumberOnCertificate := true} =
      some (0,0) ∧
    carrierLotAmounts true foreignFreight = some (50000,0) := by decide +kernel
end TaxLaw.StateProcedureLaw
