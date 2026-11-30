import TaxLaw.RetailPlaceRules
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure FixedRetailContract where
  entered : Date
  priceOrRentFixedOn : Date
  lease : Bool
  continuingSale : Bool
  continuingPurchase : Bool
  sellerObligatedThisPeriod : Bool
  purchaserObligatedThisPeriod : Bool
  anyPartyMayEndUnconditionallyOnNotice : Bool
  deriving Repr, ToJson, FromJson
def fixedForParty (x : FixedRetailContract) (seller : Bool) : Option Date :=
  let bound := if seller then x.sellerObligatedThisPeriod && (!x.lease || x.continuingSale)
      else x.purchaserObligatedThisPeriod && (!x.lease || x.continuingPurchase)
  if !bound || !x.entered.valid || !x.priceOrRentFixedOn.valid then none
  else some (if civilDay x.entered ≥ civilDay x.priceOrRentFixedOn
      then x.entered else x.priceOrRentFixedOn)
structure CommonCarrierAircraft where
  purchaserOperatesAircraft : Bool
  purchasedFuelOrPetroleum : Bool
  directlyExclusivelyInCarrierOfPersonsOrProperty : Bool
  principallyOutsideCountyOfSale : Bool
  stateFederalOrForeignAuthority : Bool
  forHireOrCompensation : Bool
  certificateOfPublicConvenienceAndNecessity : Bool
  deriving Repr, ToJson, FromJson
def aircraftProperty (x : CommonCarrierAircraft) :=
  x.purchaserOperatesAircraft && !x.purchasedFuelOrPetroleum &&
    x.directlyExclusivelyInCarrierOfPersonsOrProperty && x.stateFederalOrForeignAuthority
def aircraftOriginExempt (x : CommonCarrierAircraft) :=
  aircraftProperty x && x.principallyOutsideCountyOfSale
def aircraftUseExempt (x : CommonCarrierAircraft) :=
  aircraftProperty x && x.forHireOrCompensation && x.certificateOfPublicConvenienceAndNecessity
inductive RegisteredTransport where
  | noncommercial4000 | commercial4000 | licensedAircraft21411 | undocumentedVessel9840
  deriving Repr, DecidableEq, ToJson, FromJson
structure RegisteredSale where
  item : RegisteredTransport
  registration : Option BusinessPlace
  registeredBusinessAddress : Bool
  buyerSignedUnderPenaltyOfPerjury : Bool
  declaresPrincipalResidence : Bool
  declaresOperationFromBusinessAddress : Bool
  deriving Repr, ToJson, FromJson
def registeredOutside (v : RegisteredSale) (sites : List Nat) :=
  v.registration.any (fun a => !(firstUseKey a).any sites.contains)
def declaredOutside (commercial : Bool) (v : RegisteredSale) (sites : List Nat) :=
  registeredOutside v sites && v.buyerSignedUnderPenaltyOfPerjury &&
    (if commercial then v.item == .commercial4000 && v.registeredBusinessAddress &&
         v.declaresOperationFromBusinessAddress
     else v.item != .commercial4000 && v.declaresPrincipalResidence)

-- The seller's aggregate includes all §267(b) related persons and
-- marketplace sales. The threshold sale itself precedes the new duty
-- under Regulation 1827(c)(3)(B).
structure DistrictPurchase where
  order : RetailSiteOrder
  fixed : Option FixedRetailContract
  aircraft : Option CommonCarrierAircraft
  registered : Option RegisteredSale
  forUseHere : Option Nat
  onlyPreparatoryActsForSubsequentExclusiveUseOutsideTaxingDistricts : Bool
  partOneSalesExemption : Bool
  partOneUseExemption : Bool
  exemption6366Or6366_1 : Bool
  validResaleCertificate : Bool
  sellerPermit6067 : Bool
  directCertificate : Option UsePaymentEvidence
  inOrDeliveredCalifornia : Retail.Years
  deriving Repr, ToJson, FromJson
structure TaxDistrict where
  levyId : Nat
  sites : List Nat
  enacted : Date
  operative : Date
  ceasedOn : Option Date
  ppm : Nat
  officesOrOtherPhysicalPlace : Bool
  representative : Retail.Representative
  rentalsOfPropertyHere : Bool
  priorYearSubstantialPhysicalPresence : Bool
  otherSubstantialOrFederallyPermittedNexus : Bool
  orderSolicitedOrReceivedHereDirectlyOrThroughAuthorizedPerson : Bool
  otherParticipationHere : Bool
  -- Same property only. Report tax or its reimbursement once.
  paidOnOriginCents : Nat
  deriving Repr, ToJson, FromJson
def districtDatesGood (d : TaxDistrict) :=
  d.enacted.valid && d.operative.valid && civilDay d.enacted ≤ civilDay d.operative &&
    !d.ceasedOn.any (fun t => !t.valid || civilDay t < civilDay d.operative)
def districtOpenOn (d : TaxDistrict) (t : Date) :=
  districtDatesGood d && t.valid && civilDay d.operative ≤ civilDay t &&
    !d.ceasedOn.any (fun last => civilDay last ≤ civilDay t)
def includesSite (d : TaxDistrict) : LocationEffect → Bool
  | .inCalifornia n => d.sites.contains n
  | _ => false
def transportDelivery (q : DistrictPurchase) (d : TaxDistrict) (commercial : Bool) :=
  q.registered.any (fun v => declaredOutside commercial v d.sites)
def dispatchedOutsideDistrict (q : DistrictPurchase) (d : TaxDistrict) :=
  let r := q.order
  let shipped := r.contractRequiresShipment && !r.deliveredHere.any d.sites.contains &&
      [Dispatch.byRetailer,.byAgent,.sellerToCommonCarrier,.sellerToOtherCarrier].contains r.dispatch
  !q.forUseHere.any d.sites.contains &&
    (shipped || transportDelivery q d false || transportDelivery q d true)
def districtParticipation (q : DistrictPurchase) (d : TaxDistrict) :=
  let r := q.order
  (r.dispatch != .customerPickup && r.deliveredHere.any d.sites.contains) ||
    d.orderSolicitedOrReceivedHereDirectlyOrThroughAuthorizedPerson || d.otherParticipationHere
def vehicleRegisteredHere (q : DistrictPurchase) (d : TaxDistrict) :=
  q.registered.any (fun v => (v.registration.bind firstUseKey).any d.sites.contains)
def independentDistrictNexus (q : DistrictPurchase) (d : TaxDistrict) :=
  q.order.sale.sellerIsRetailer && (vehicleRegisteredHere q d || d.officesOrOtherPhysicalPlace ||
    q.order.californiaRetailPlaces.any d.sites.contains || Retail.representative d.representative ||
    d.rentalsOfPropertyHere || d.priorYearSubstantialPhysicalPresence ||
    d.otherSubstantialOrFederallyPermittedNexus)
def economicDutyOperative (x : Date) := x.valid && x.stamp ≥ 20190425
def districtEconomicDuty (q : DistrictPurchase) :=
  q.order.sale.sellerIsRetailer && economicDutyOperative q.order.sale.date &&
    Retail.reaches q.inOrDeliveredCalifornia
def districtDefinition (q : DistrictPurchase) (d : TaxDistrict) : Local.District :=
  ⟨d.enacted,d.operative,d.ppm,independentDistrictNexus q d,districtParticipation q d,
    vehicleRegisteredHere q d,!q.order.jetFuel && q.aircraft.any aircraftUseExempt⟩
def districtOrder (q : DistrictPurchase) (d : TaxDistrict) (seller : Bool) : Local.Order :=
  let years := q.inOrDeliveredCalifornia
  let valid := economicDutyOperative q.order.sale.date
  ⟨q.fixed.bind (fun f => fixedForParty f seller),
    q.fixed.any (·.anyPartyMayEndUnconditionallyOnNotice),
    includesSite d (regionalRetailPlace false q.order),dispatchedOutsideDistrict q d,
    !q.order.jetFuel && q.aircraft.any aircraftOriginExempt,
    if valid then years.prior.sum else 0,if valid then years.beforeThisSale.sum else 0,
    localBillCents q.order.price⟩
def protectsFixedAmount (q : DistrictPurchase) (d : TaxDistrict) (seller : Bool) :=
  Local.obligated (districtOrder q d seller) (districtDefinition q d)
def canTerminateContract (q : DistrictPurchase) :=
  q.fixed.any (·.anyPartyMayEndUnconditionallyOnNotice)
theorem cancellation_defeats_both (q : DistrictPurchase) (d : TaxDistrict) (seller : Bool)
    (h : canTerminateContract q) : protectsFixedAmount q d seller = false :=
  Local.can_cancel _ _ h
end TaxLaw.StateProcedureLaw
