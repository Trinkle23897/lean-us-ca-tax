import TaxLaw.DatedCaliforniaFuelRates
import TaxLaw.FuelPrepaymentAccounts

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- Effective day, gasoline, diesel, then jet fuel, in mills per gallon.
-- https://cdtfa.ca.gov/taxes-and-fees/prepayment-rates-fuels.htm
def prepaymentTable : List (Nat × Nat × Nat × Nat) :=
  [(20260701,80,425,145),(20250701,75,385,125),(20240701,80,445,150),
   (20231001,80,500,185),(20230701,80,345,185),(20221001,90,330,180),
   (20220701,90,470,180),(20210701,55,270,75),(20200701,50,260,81),
   (20190701,60,320,106),(20180701,60,310,105),(20171101,50,250,85),
   (20170701,50,180,85),(20160701,50,170,70),(20150401,50,225,115),
   (20140701,65,270,175),(20130701,70,280,180),(20120701,70,290,180),
   (20120401,70,265,180),(20110701,55,250,140),(20110401,55,180,140),
   (20100701,55,160,120),(20100401,185,160,120),(20090101,120,135,105),
   (20080401,165,155,125),(20070401,170,160,125),(20060401,145,145,110),
   (20050401,115,105,75),(20040401,100,80,50),(20030401,90,70,45)]
def initialMotorRate (k : Merchants.Product) (d : Date) :=
  k == .motorExAviation && d.valid && 19860701 ≤ d.stamp && d.stamp ≤ 19870331
def datedPrepayment (k : Merchants.Product) (d : Date) : Option Nat := do
  guard (d.valid && d.stamp ≤ 20270630)
  if initialMotorRate k d then return 40
  let (_,motor,diesel,jet) ← prepaymentTable.find? fun r => r.1 ≤ d.stamp
  return match k with | .motorExAviation => motor | .diesel => diesel | .jet => jet
structure PrepaymentStudy where
  determinationYear : Nat
  combinedSpecifiedStateConstitutionAndLocalRatePPM : Nat
  additionalDiesel6051_8PPM : Nat
  industryPricesMillsNetOfRequiredTaxes : List Nat
  priceChanged : Bool
  gasolineSalesExemptionEnacted : Bool
  dieselSalesRateChanged : Bool
  consistentExcessOrSignificantShortfall : Bool
  riskOfSuchExcessOrShortfall : Bool
  deriving Repr, ToJson, FromJson
def studyRate (k : Merchants.Product) (s : PrepaymentStudy) : Option Nat := do
  let xs := s.industryPricesMillsNetOfRequiredTaxes
  guard (!xs.isEmpty)
  let rate := s.combinedSpecifiedStateConstitutionAndLocalRatePPM + (if k == .diesel then s.additionalDiesel6051_8PPM else 0)
  let units := 25000000 * xs.length
  return 5 * ((4 * rate * xs.sum + units / 2) / units)
def mayChangeRate (k : Merchants.Product) (s : PrepaymentStudy) :=
  let change := s.priceChanged || (k == .motorExAviation && s.gasolineSalesExemptionEnacted) ||
    (k == .diesel && s.dieselSalesRateChanged)
  change && (s.consistentExcessOrSignificantShortfall || (k != .jet && s.riskOfSuchExcessOrShortfall))
def determinationRow (yes : Bool) (k : Merchants.Product) (s : PrepaymentStudy) :=
  let year := s.determinationYear
  let active := yes && year ≥ 2013
  let computed := studyRate k s
  let basis := if k == .motorExAviation then "Self-service prices across grades, net of sales tax."
    else "Industry report prices net of sales and state excise taxes."
  fuelTerm active basis ++ fuelTerm active "Nominal dates for determination, latest immediate notification to all dealers, and effective day." ++
   [clause active False (.date ⟨year,3,1⟩),clause active False (.date ⟨year,5,1⟩),clause active False (.date ⟨year,7,1⟩),
    clause (active && computed.isSome) False (.millsPerGallon (computed.getD 0)),
    clause (active && computed.isNone) False (.review "Check industry prices and rates used to set the published rate.")] ++
    fuelTerm (active && mayChangeRate k s) "Board may readjust."

inductive AssessedFuelEvent where
  | imposed | exceptDyed60100 | exceptTrain60100Or7401 | deemedJetAsDiesel | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive JetBulkEvent where
  | refinery60052a1 | entry60052b1 | removal60052c | otherOrNonbulk
  deriving DecidableEq, Repr, ToJson, FromJson
structure RetailFuelEvent where
  product : Merchants.Product
  aviationGasolineForAircraftPropulsion : Bool
  supplierUnderPart2Or31 : Bool
  serviceStationCapacity : Bool
  jetDealerCapacity : Bool
  removalEntryOrSaleHere : Bool
  event : AssessedFuelEvent
  jetBulk : JetBulkEvent
  motorSalePart2 : Bool
  insideTerminal : Bool
  titlePossessionExchangeOrBarterForConsideration : Bool
  inventoryPositionTransferredToNewPositionholder : Bool
  deriving Repr, ToJson, FromJson
def coveredLiquid (x : RetailFuelEvent) := !x.aviationGasolineForAircraftPropulsion
def outsideTransfer (x : RetailFuelEvent) := !x.insideTerminal && x.titlePossessionExchangeOrBarterForConsideration
def insideTransfer (x : RetailFuelEvent) := x.insideTerminal && x.inventoryPositionTransferredToNewPositionholder
def prepaidDealer (x : RetailFuelEvent) : Merchants.Dealer :=
  let k := x.product
  let sale := if k == .motorExAviation then x.motorSalePart2 else outsideTransfer x || insideTransfer x
  let tax := x.event == .imposed || x.event == .exceptTrain60100Or7401 ||
    (k == .diesel && x.event == .exceptDyed60100) || (k == .jet && x.event == .deemedJetAsDiesel)
  ⟨k,x.supplierUnderPart2Or31,x.serviceStationCapacity,x.jetDealerCapacity,x.jetBulk != .otherOrNonbulk,
   coveredLiquid x && x.removalEntryOrSaleHere && tax,sale⟩
def fuelDefinitionRows (src : String) (x : RetailFuelEvent) : Plan FuelEffect :=
  let p := prepaidDealer x
  let jet := p.kind == .jet
  let special := p.kind != .motorExAviation
  ⟨src,[fuelTerm (p.kind != .diesel) "Part 2 definitions apply subject to express exceptions.",
    fuelTerm (!coveredLiquid x) "Aviation gasoline for aircraft propulsion excluded.",
    fuelTerm (p.kind == .diesel) "Part 31 diesel definitions apply.",
    fuelTerm (coveredLiquid x && Merchants.wholesale p) "Wholesaler.",
    fuelTerm (special && (outsideTransfer x || insideTransfer x)) "Sale of jet or diesel fuel.",
    fuelTerm (special && outsideTransfer x) "Transfer outside terminal for consideration.",
    fuelTerm (special && insideTransfer x) "Buyer becomes terminal positionholder.",
    fuelTerm (jet && p.jetBulk60052a1b1OrC) "Listed jet bulk transfer excepted." ++
      fuelTerm (jet && !p.jetBulk60052a1b1OrC) "Apply diesel timing and collection rules."]⟩

structure MotorContractSale where
  buyerWholesaler : Bool
  maintainsMotorFuelSalesStorage : Bool
  resoldToStateOrInstrumentalityUnderContract : Bool
  furnishedAndRetainedPrescribedCertificate : Bool
  tookPossession : Bool
  intoStateOwnedOrLeasedTanks : Bool
  viaSellerFacilitiesOrCarrierContractedBySeller : Bool
  deriving Repr, ToJson, FromJson
def stateMiddleman (p : MotorContractSale) := p.buyerWholesaler && !p.maintainsMotorFuelSalesStorage
def stateDelivery (p : MotorContractSale) := p.intoStateOwnedOrLeasedTanks && p.viaSellerFacilitiesOrCarrierContractedBySeller
structure BulkDelivery where
  dieselSalesMeasure : Nat
  deliveredIntoTankGallons : Nat
  cardKeyOrOtherUnattended : Bool
  deriving Repr, ToJson, FromJson
structure FarmPrepaymentRequest where
  priorYearExemptDieselAndTotalCountyTaxableSales : Nat × Nat
  deliveries : List BulkDelivery
  ordinaryResaleToDieselConsumers : Bool
  properlyIssuedCertificateSpecifyingReasonableVolume : Bool
  sellerTookTimelyGoodFaithOrProvedQualifyingSale : Bool
  sellerClaimsForPeriod : Bool
  coveredMilliGallons : Nat
  deriving Repr, ToJson, FromJson
-- Regulation 1598.1(b) requires more than half. A delivery meeting both tests counts once.
def farmPrepaymentCertificate (x : FarmPrepaymentRequest) : Merchants.FarmCertificate :=
  let base := x.priorYearExemptDieselAndTotalCountyTaxableSales
  let eligible := x.deliveries.filter fun p => p.deliveredIntoTankGallons ≥ 500 || p.cardKeyOrOtherUnattended
  let measure (rows : List BulkDelivery) : Nat := (rows.map BulkDelivery.dieselSalesMeasure).sum
  ⟨base.1,base.2,decide (2*measure eligible > measure x.deliveries),
    base.1 ≤ base.2 && x.ordinaryResaleToDieselConsumers && x.properlyIssuedCertificateSpecifyingReasonableVolume &&
      x.sellerTookTimelyGoodFaithOrProvedQualifyingSale && x.sellerClaimsForPeriod,x.coveredMilliGallons⟩
structure RetailFuelLot where
  day : Date
  movement : RetailFuelEvent
  milliGallons : Nat
  contractSale : MotorContractSale
  farm : Option FarmPrepaymentRequest
  subsequentSaleByNonretailer : Bool
  rateIfOutsideTableInMills : Option Nat
  rateStudy : PrepaymentStudy
  soldMilliGallonsInPeriod : Nat
  collectedPrepaymentsInPeriodCents : Nat
  taxPaidMilliGallonsPurchasedInPeriod : Nat
  prepaymentsMadeInPeriodCents : Nat
  remittedToBoardCents : Nat
  retailerPaidWithProofAccepted : Bool
  consumingSupplierOrWholesalerPaidUse : Bool
  retailerClaim : Bool
  consumedAsSupplierOrWholesaler : Bool
  issuedResaleCertificate : Bool
  reportedAndPaidUseOnConsumption : Bool
  acquisitionPrepaymentCents : Nat
  retainedPrepaymentAndPaymentProof : Bool
  deriving Repr, ToJson, FromJson
def assessedLot (p : RetailFuelLot) : Merchants.FuelSale :=
  let m := p.contractSale
  ⟨p.day,prepaidDealer p.movement,p.milliGallons,stateMiddleman m && m.resoldToStateOrInstrumentalityUnderContract,
    m.furnishedAndRetainedPrescribedCertificate && !m.tookPossession && stateDelivery m,p.farm.map farmPrepaymentCertificate⟩
def fuelPurchaseCredit (p : RetailFuelLot) :=
  coveredLiquid p.movement && p.retainedPrepaymentAndPaymentProof && p.acquisitionPrepaymentCents > 0 &&
   (p.retailerClaim || p.consumedAsSupplierOrWholesaler && (!p.issuedResaleCertificate || p.reportedAndPaidUseOnConsumption))
def prepayCents (b : Bool) (n : Nat) : List (Norm FuelEffect) :=
  [clause b False (.microDollars (10000*n))]
def fuelPrepaymentRows (src : String) (p : RetailFuelLot) : Plan FuelEffect :=
  let q := assessedLot p
  let d := q.person
  let k := d.kind
  let m := p.contractSale
  let sold := Merchants.sold q
  let units := if sold then Merchants.fuelUnits q else p.milliGallons
  let rate := datedPrepayment k p.day <|> p.rateIfOutsideTableInMills
  let inState := coveredLiquid p.movement && p.day.valid && p.movement.removalEntryOrSaleHere &&
    (k != .diesel || !sold || Merchants.farmFree q.farm ≤ p.milliGallons) &&
    !(k == .jet && d.jetBulk60052a1b1OrC)
  let supply := inState && (Merchants.activeSupplier d || (sold && p.subsequentSaleByNonretailer))
  let w := inState && Merchants.wholesale d && sold
  let charge := fun b => fuelVolumeRow b "Chargeable volume" units ++ fuelTaxRow b units rate
  let charged := (units * rate.getD 0 + 5000) / 10000
  let cleared := p.retailerPaidWithProofAccepted || p.consumingSupplierOrWholesalerPaidUse
  let excess := p.collectedPrepaymentsInPeriodCents - p.prepaymentsMadeInPeriodCents
  let credit := fuelPurchaseCredit p
  let resale := p.issuedResaleCertificate && p.consumedAsSupplierOrWholesaler && p.reportedAndPaidUseOnConsumption
  let state := inState && sold && k == .motorExAviation && ReturnsAndCollectionLaw.fuelDealer d &&
    q.buyerWholesalerNoMotorStorageResellsByStateContract
  let study := fun fuel => determinationRow (k == fuel) fuel p.rateStudy
  ⟨src,[charge (supply && !w) ++
      fuelTerm (supply && sold && units>0) "Collect at sale rate. Supplier states charge separately and reports and pays for sale period." ++
      fuelTerm (supply && !sold) "Supplier prepays without sale." ++
      fuelTerm (supply && d.supplyingUnderPart2or31 && sold) "Remaining supplier debt for this lot." ++
      prepayCents (supply && d.supplyingUnderPart2or31 && sold && rate.isSome) (if cleared then 0 else charged-p.remittedToBoardCents) ++
      [clause (!p.day.valid || (sold && k == .diesel && Merchants.farmFree q.farm > p.milliGallons)) False
        (.review "Check date and allocate the certificate to this lot.")],
    charge w ++ fuelTerm (w && units > 0) "Wholesaler collects and separately states payment on invoice or other evidence.",
    fuelTerm w "Wholesaler files prescribed report for sale period.",
    fuelVolumeRow w "Sold and collected" p.soldMilliGallonsInPeriod ++ prepayCents w p.collectedPrepaymentsInPeriodCents,
    fuelVolumeRow w "Purchased tax-paid and prepaid" p.taxPaidMilliGallonsPurchasedInPeriod ++ prepayCents w p.prepaymentsMadeInPeriodCents,
    fuelTerm w "Excess and outstanding wholesaler debt." ++ prepayCents w excess ++
      prepayCents w (if p.retailerPaidWithProofAccepted then 0 else excess-p.remittedToBoardCents),
    fuelTerm (credit && resale) "Consumption after resale certificate. Credit in prepayment period.",
    fuelTerm credit "Sale-period credit. Upstream noncompliance cannot bar credit. Count the prepayment once." ++
      prepayCents credit p.acquisitionPrepaymentCents,
    [clause (initialMotorRate k p.day) False (.millsPerGallon 40)],
    fuelTerm (p.day.valid && 20130101 ≤ p.day.stamp && p.day.stamp ≤ 20130630) "Hold January 1 rate unchanged.",
    study .motorExAviation,study .jet,study .diesel,
    fuelTerm (state && q.certificateFurnishedAndRetainedNeverPossessedPrescribedDeliveryStateTanks) "State resale exempt from prepayment.",
    fuelTerm state "Buyer furnishes prescribed certificate and seller retains it.",
    fuelTerm (state && !m.tookPossession) "No possession.",fuelTerm (state && stateDelivery m) "Direct delivery to state tanks.",
    fuelTerm (stateMiddleman m) "Qualifying buyer."]⟩
def dyedSale : RetailFuelEvent :=
  ⟨.diesel,false,true,false,false,true,.exceptDyed60100,.otherOrNonbulk,false,false,true,false⟩
def saleStudy : PrepaymentStudy := ⟨2025,72500,40000,[4100,4500],true,false,false,false,true⟩
def dyedLot : RetailFuelLot :=
  ⟨⟨2025,7,1⟩,dyedSale,1000000,⟨false,false,false,false,false,false,false⟩,none,false,none,saleStudy,
    1000000,38500,0,0,8500,false,false,true,false,false,false,38500,true⟩
theorem prepayment_dates_and_formula :
    datedPrepayment .diesel ⟨2025,6,30⟩ = some 445 ∧ datedPrepayment .diesel ⟨2025,7,1⟩ = some 385 ∧
    studyRate .diesel saleStudy = some 385 ∧ mayChangeRate .jet saleStudy = false ∧
    Merchants.activeSupplier (prepaidDealer dyedSale) = true ∧
    Merchants.activeSupplier (prepaidDealer {dyedSale with product := .jet, event := .deemedJetAsDiesel, jetBulk := .entry60052b1}) = false := by
  decide +kernel
end TaxLaw.StateProcedureLaw
