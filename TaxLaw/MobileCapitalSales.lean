import TaxLaw.FoodSalesAndMeals
import TaxLaw.CarrierReceiptsExemption
import TaxLaw.WatercraftPerformance
import TaxLaw.VehicleExportAffidavits
import TaxLaw.InterstateSalesAndUses
import TaxLaw.UnitedStatesPurchases

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
open California.Statute (plusDays)
def aircraftRows (src : String) (p : CarrierTransaction) : Plan RegionalEffect :=
  let lease := src == "6366.1"
  let s := p.supply
  let a := carrierGrant lease p
  let yes := a == some true
  let check := seek a.isNone "Check dates and net of self and related receipts."
  let carrier := airlineBooks p && !station s && (p.user matches .commonCarrier ..)
  let low := carrier && presumedNotCommon p
  let excluded := regionalRow carrier "Exclude own and related compensation. Net annual receipts follow." ++
    regionalAmount carrier (netCarrierSales p)
  let presumed := regionalRow low "Presumption against regular carrier business. Board may accept contrary evidence." ++
    regionalRow (low && (p.user matches .commonCarrier _ _ true)) "Presumption rebutted."
  if lease then
    ⟨src,[retailExempt (yes && (s matches .aircraft)) ++ check,
      retailExempt (yes && (s matches .soldToMakerForAircraftItWillLease _)),presumed,excluded]⟩
  else
    ⟨src,[retailExempt yes ++ check,retailCriterion (yes && (s matches .aircraft)),
      retailCriterion (yes && station s),retailCriterion (s matches .portableGroundOperationOrIntegralComponent false),
      retailCriterion (yes && (s matches .maintenance ..)),presumed,excluded]⟩
structure MarineTransaction where
  amountsInCents : Products.WaterSale
  deriving Repr, ToJson, FromJson
def belowMarineThreshold (c : Products.WaterSale) :=
  10*c.yearlyReceipts ≤ c.cost && c.yearlyReceipts ≤ 2500000
def marineTransactionRows (src : String) (p : MarineTransaction) : Plan RegionalEffect :=
  let x := p.amountsInCents
  let valid := (src == "6368.1") == x.leasedOrForLease
  let low := belowMarineThreshold x
  let fishLow := decide (x.fishingReceipts < 2000000)
  let freight := x.interstateForeignForHire && (!low || x.rebutTransport)
  let sea := x.regularCommercialFishingOutsideStateWaters && (!fishLow || x.rebutFishing)
  let platform := offshore x
  let r := fun b => regionalRow (valid && b)
  ⟨src,[retailExempt (valid && x.watercraftOrComponentOrCoveredServices && (freight || sea || platform)) ++
      seek (!valid) "Check lease status. Supply all amounts in cents.",
    r freight "Principal interstate or foreign transportation for hire.",r sea "Regular commercial deep sea fishing.",
    r platform "Offshore transport for hire for at least 80% of functional time.",
    r fishLow "Rebuttable presumption against regular commercial fishing.",
    r low (if x.leasedOrForLease then "Low annual carrier rental receipts of lessor. Rebuttable presumption."
           else "Low annual transport receipts of user. Rebuttable presumption.")]⟩

def exportVehicleRows (src : String) (rule : DeliveryLaw) (p : Shops.ExportTruck × Bool) : Plan RegionalEffect :=
  let (v,actuallyPurchasedForUseOutsideOrExclusiveCommerce) := p
  let plant := rule == .plant
  let a := truckAtDelivery rule v
  let ok := actuallyPurchasedForUseOutsideOrExclusiveCommerce && a.isSome && a != some .denied
  let n := if plant then 30 else Shops.maximumDays v
  let first := regionalRow ok (if plant then "Part 1 sale and use exemption." else "Exempt including local and district taxes.") ++
    dueOn v.delivered.valid (plusDays n v.delivered) ++ seek a.isNone "Check edition, delivery, departure and registration."
  let r := retailCriterion
  let alternate := v.evidenceDOTOrUnified && v.exclusivelyInterstateOrForeign
  let left := r (Shops.outBy n v)
  if plant then ⟨src,[first,r v.evidenceOutsideRegistration,r v.nonresidentOutsideDealerOutsideUseWithAffidavit,left]⟩
  else
    let base := [first,r (v.evidenceOutsideRegistration && v.evidenceOutsideLicense),
      r (alternate && v.permanentTrailerPlate && v.kind == .trailerOrSemi)]
    let affidavit := r v.specifiedDealerAndExclusiveUseAffidavit
    let day := startsOn true ⟨2029,1,1⟩
    let say := regionalRow true
    if rule == .successorDealer then ⟨src,base ++ [affidavit,left,day]⟩
    else ⟨src,base ++ [r (alternate && v.approvedInternationalRegistration),affidavit,left,
      say "Section 41 extension findings.",say "Parity for commercial trucks.",say "Parity for used trailers and semitrailers.",
      say "Encourage qualifying sales for interstate use.",say "Repeal." ++ day]⟩

structure CleanVehicleSale where
  on : Date
  implementingBodyApprovedIndividual : Bool
  vehicleGrantLetterToSameBuyer : Bool
  price : Nat
  totalRatePPM : Nat
  reportYear : Nat
  deriving Repr, ToJson, FromJson
def cleanReduction (p : CleanVehicleSale) :=
  (Products.clean p.on.year p.implementingBodyApprovedIndividual p.vehicleGrantLetterToSameBuyer).effect
def cleanVehicleRows (src : String) (p : CleanVehicleSale) : Plan RegionalEffect :=
  let yes := p.on.valid && cleanReduction p == .specifiedRate 39375
  let priced := yes && p.totalRatePPM ≥ 39375
  let say := regionalRow true
  ⟨src,[regionalRow yes "Partial relief. Rate and amount exempt, then residual rate and tax." ++
      rateOn priced 39375 p.price ++ rateOn priced (p.totalRatePPM-39375) p.price ++
      seek (yes && !priced) "Check total rate and exempt state share.",
    say "Clean Cars 4 All definitions.",retailCriterion (p.vehicleGrantLetterToSameBuyer && p.implementingBodyApprovedIndividual),
    retailCriterion p.implementingBodyApprovedIndividual,say "Local and district levies excluded.",
    say "Exclude §§6051.2, 6201.2, Article XIII §35 and Local Revenue Fund 2011 levies.",
    say "Section 41 findings.",say "Encourage low-income drivers to scrap polluting cars and obtain low- or zero-emission replacements.",
    say "Performance indicators.",say "Count taxpayers claiming exemption.",say "Total dollars exempted.",
    say "Count qualifying buyers by bracket.",say "CDTFA annual analysis and Government Code §9795 report to Legislature." ++
      dueOn (2024 ≤ p.reportYear && p.reportYear < 2028) ⟨p.reportYear,3,1⟩,say "Repeal." ++ startsOn true ⟨2028,1,1⟩]⟩

inductive ExportRoute where
  | retailer | compensatedCarrierOfOthersGoods | customsBroker | shippingPreparerOrArranger | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure GoodsShipment where
  route : ExportRoute
  retailerSentOrTendered : Bool
  saleRequiresOutOfStateShipment : Bool
  shippedOutsideState : Bool
  buyerHiredAgent : Bool
  newMotorVehicle : Bool
  foreignResidentOrderedWithAuthorizedHomeDealerBeforeUSArrival : Bool
  section6700_1Permit : Bool
  dayRetailerDroveOrShippedToNonUS : Option Date
  firstAndLastValidTransitDays : Option (Date × Date)
  deriving Repr, ToJson, FromJson
def exportRouteRows (src : String) (q : GoodsShipment) : Plan RegionalEffect :=
  let path := q.retailerSentOrTendered && q.route != .other
  let definition := retailCriterion (q.route == .compensatedCarrierOfOthersGoods || q.route == .shippingPreparerOrArranger)
  if src == "6396" then
    let ok := Shops.interstate ⟨q.saleRequiresOutOfStateShipment,q.shippedOutsideState,path,q.buyerHiredAgent⟩
    ⟨src,[regionalRow ok "Out-of-state shipment exempt from sales tax.",definition]⟩
  else
    let port := path && q.firstAndLastValidTransitDays.any
      (fun d => q.dayRetailerDroveOrShippedToNonUS.any (withinProgram d.1 d.2))
    let a := interstateEffect src (.foreignCar ⟨q.newMotorVehicle,
      q.foreignResidentOrderedWithAuthorizedHomeDealerBeforeUSArrival,q.section6700_1Permit,port⟩)
    ⟨src,[retailExempt (a == some .exemptBoth),retailCriterion q.section6700_1Permit,retailCriterion port,definition]⟩
def publicBuyerRows (src : String) (p : PublicSale) : Plan RegionalEffect :=
  let b := publicTransaction p == .excludeReceipts p.receiptsCents
  let a := p.purchaser
  ⟨src,[regionalRow b "Exclude receipts from sales tax." ++ regionalAmount b p.receiptsCents ++
      regionalRow (realtyRule p) "Section 6384: include California realty contractor receipts.",
    retailCriterion (a == .usOrUnincorporated),retailCriterion (a == .incorporated true),
    retailCriterion (a == .americanRedCross)]⟩
def interstatePartRows (src : String) (p : SaleExemptionsLaw.Transfer) : Plan RegionalEffect :=
  let role := interstateEffect src p
  let note := if src == "6402" then regionalRow true "Apply federal Surplus Property Act of 1944 definitions."
    else retailCriterion (p matches .railroad true true _ _)
  ⟨src,[regionalRow (role == some .exemptUse) "Use tax exemption." ++ seek role.isNone "Match transaction to section.",note]⟩

structure SpaceUse where
  capableOrComponent : Bool
  toGoAboardSuchFacility : Bool
  fuelUnsuitableForMotorVehicles : Bool
  fuelProducedSoldAndUsedExclusivelyForSpace : Bool
  suborbitalOrbitalOrInterplanetary : Bool
  intendedForLaunch : Bool
  launchAbortedDelayedOrVehicleDestroyed : Bool
  deriving Repr, ToJson, FromJson
def spaceSaleRows (src : String) (s : SpaceUse) : Plan RegionalEffect :=
  let part := s.capableOrComponent || s.toGoAboardSuchFacility
  let fuel := s.fuelUnsuitableForMotorVehicles && s.fuelProducedSoldAndUsedExclusivelyForSpace
  let launch := s.suborbitalOrbitalOrInterplanetary && s.intendedForLaunch
  let role := Products.sector (.space launch part fuel s.launchAbortedDelayedOrVehicleDestroyed)
  ⟨src,[retailExempt (role.effect == .exemptBoth),regionalRow true "Space flight definitions.",retailCriterion (part || fuel),
    retailCriterion s.capableOrComponent,regionalRow s.toGoAboardSuchFacility "Includes returned property.",
    retailCriterion fuel,retailCriterion s.suborbitalOrbitalOrInterplanetary,
    regionalRow launch "Delay, cancellation, launch failure or destruction does not defeat exemption." ++
      regionalRow (!s.intendedForLaunch) "Material excluded."]⟩

def shippingCents (lease : Bool) : Products.WaterSale :=
  {captain lease 80 with yearlyReceipts := 2500000, cost := 27500000,fishingReceipts := 1999900}
def exportNewCar : GoodsShipment :=
  ⟨.compensatedCarrierOfOthersGoods,true,true,true,true,true,true,true,some ⟨2025,7,31⟩,
    some (⟨2025,7,2⟩,⟨2025,7,31⟩)⟩
theorem carrier_receipts_and_departure :
    carrierGrant false (atFiftyThousand false) = some false ∧
    carrierGrant true (atFiftyThousand true) = some true ∧
    belowMarineThreshold (shippingCents true) = true ∧
    belowMarineThreshold {shippingCents true with yearlyReceipts := 2500001} = false ∧
    offshore (shippingCents true) = true ∧
    truckAtDelivery .interimDealer (Shops.outgoing true 75) = some .includingLocalAndDistrict ∧
    truckAtDelivery .interimDealer (Shops.outgoing true 76) = some .denied ∧
    truckAtDelivery .successorDealer (laterLoad true) = some .denied := by decide +kernel
end TaxLaw.StateProcedureLaw
