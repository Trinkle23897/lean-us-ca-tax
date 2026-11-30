import TaxLaw.ModelFuelEconomy
import TaxLaw.ChargesForGoods
namespace TaxLaw.RetailTransactionsLaw
open Lean
/-! 2025 tax-exclusive prices. A dealer sells an ordinary truck to
a California end user. The consideration already includes the cost of
the tires. The buyer reimburses only the net federal retail tax. -/
open California

def cfPrice (beforeTax federalRetail manufacturerPassThrough : Nat) :=
 beforeTax +
   (if Shops.excludedLevy (GoodsLaw.convertLine .usRetailNonmanufacturer) then 0 else federalRetail) +
   (if Shops.excludedLevy (GoodsLaw.convertLine
     (.gasolineProductionOrImportOrOtherManufacturer false false false))
    then 0 else manufacturerPassThrough)

theorem independent_retail_bases (price federalRetail manufacturerCharge : Nat) :
 cfPrice price federalRetail manufacturerCharge=price+manufacturerCharge := by
 simp [cfPrice,Shops.excludedLevy,GoodsLaw.convertLine]

structure TruckInvoice where
 sale : Sale4051
 registrationPlace : California.Sales.Location
 road : HighwayUse
 singleCADealerSaleFirstUseAndSeparateReimbursements : Bool
 ordinaryPricingOneRegistrationAndNoOtherExemptions : Bool
 disjointTiresAllTaxEventsAndLoadCertificationsVerified : Bool
 deriving Repr, ToJson, FromJson

def pricedDealerSale (p : Price4052) :=
 !p.nonArmsLengthBelowFairMarket && !p.producerImporterOrCoveredRelated &&
 !p.regulatoryMarkupRequiredOnDealerSale && p.firstUserComponentValue==0 &&
 p.salesTaxNotStatedSeparately==0

def matchingTruck (x : TruckInvoice) :=
 x.singleCADealerSaleFirstUseAndSeparateReimbursements &&
 x.ordinaryPricingOneRegistrationAndNoOtherExemptions &&
 x.disjointTiresAllTaxEventsAndLoadCertificationsVerified &&
 x.sale.date.valid2025 && x.sale.facts.article != .trailer &&
 x.sale.listedHighwayArticle && payer4052 x.sale.facts == some .seller &&
 pricedDealerSale x.sale.facts.price && !taxFreeArticle x.sale.design &&
 x.road.purpose.machinery.isNone &&
 x.road.period.firstUSPublicHighwayUse.valid2025 &&
 x.road.period.firstUSPublicHighwayUse.stamp ≥ x.sale.date.stamp &&
 x.sale.tiresSoldAndSubjectTo4051.all (fun t =>
    t.date.valid && t.date.stamp ≤ x.sale.date.stamp && (t.spec.maximumRatedLoadPounds-3500)%10==0)

def federalRetailCents (s : Sale4051) :=
 ((saleTax s).map (fun t => (t.payableUnits+5000)/10000)).getD 0

def stateTruckSale (x : TruckInvoice) : Sales.Transaction :=
 ⟨x.sale.date,x.registrationPlace,.retailSale,
   cfPrice (regularPrice x.sale.facts.price) (federalRetailCents x.sale) 0,.ordinary,0⟩

structure TruckTaxes where
 firstRetailExcise : Option TruckCharge
 netFederalRetailCents : Nat
 stateAndDistrict : Sales.Receipt
 highway : HighwayAccount
 saleAndPeriodLiabilitiesCents : Nat
 deriving Repr, DecidableEq, ToJson

def totalTruckTaxes (s : Sale4051) (state : Sales.Receipt) (h : HighwayAccount) : TruckTaxes :=
 ⟨saleTax s,federalRetailCents s,state,h,federalRetailCents s + state.netCents + h.statutoryFinalCents⟩

def truckInvoice (x : TruckInvoice) : Except String TruckTaxes :=
 if !matchingTruck x then .error "Check first retail sale, place, use and the individual price and tire entries."
 else if (saleTax x.sale).any (fun t => t.excessCreditUnits>0) then
   .error "Review excess tire credit separately."
 else match Sales.compute (stateTruckSale x),highwayAccount x.road with
 | .error e,_ => .error e
 | _,none => .error "Highway period, use or exemption unresolved."
 | .ok state,some h =>
    if h.statutoryFinalCents != h.instructionsFinalCents then
       .error "Expected mileage at boundary. Resolve suspension under section 4483 and Form 2290."
    else .ok (totalTruckTaxes x.sale state h)

theorem first_sale_plus_period (x : TruckInvoice) (r : TruckTaxes) (h : truckInvoice x = .ok r) :
 matchingTruck x ∧ (stateTruckSale x).priceCents=regularPrice x.sale.facts.price ∧
 r.firstRetailExcise=saleTax x.sale ∧ Sales.compute (stateTruckSale x)=.ok r.stateAndDistrict ∧
 highwayAccount x.road=some r.highway ∧ r.highway.instructionsFinalCents=r.highway.statutoryFinalCents ∧
 r.saleAndPeriodLiabilitiesCents = federalRetailCents x.sale + r.stateAndDistrict.netCents +
   r.highway.statutoryFinalCents := by
 have price : (stateTruckSale x).priceCents=regularPrice x.sale.facts.price := by
   simp [stateTruckSale,independent_retail_bases]
 unfold truckInvoice at h
 split at h <;> try contradiction
 split at h <;> try contradiction
 split at h <;> try contradiction
 split at h <;> try contradiction
 cases h
 simp only [totalTruckTaxes]
 grind

def deliveryTruck (rated : Nat) : TruckInvoice :=
 ⟨equippedTruck rated,.verifiedCity "Los Angeles" "Los Angeles",hauler 8000 8500 0,true,true,true⟩

structure PassengerInvoice where
 car : Automobile
 sale : Date
 registrationPlace : Sales.Location
 priceExclusiveOf4064 : Nat
 entireManufacturerTaxPassedThroughExtraNoOtherAdjustments : Bool
 deriving Repr, ToJson, FromJson

def passengerTax (a : PassengerInvoice) : Except String (Nat × Sales.Receipt) :=
 if !a.entireManufacturerTaxPassedThroughExtraNoOtherAdjustments then
    .error "Establish a separate, fully passed-through manufacturer levy."
 else
   let fed := 100*guzzler a.car
   (Sales.compute ⟨a.sale,a.registrationPlace,.retailSale,cfPrice a.priceExclusiveOf4064 0 fed,.ordinary,0⟩).map
     (fun q => (fed,q))

theorem passed_manufacturer_tax (x : PassengerInvoice) (fed : Nat) (r : Sales.Receipt)
    (h : passengerTax x = .ok (fed,r)) :
    fed = 100*guzzler x.car ∧ Sales.compute
      ⟨x.sale,x.registrationPlace,.retailSale,x.priceExclusiveOf4064+fed,.ordinary,0⟩=.ok r := by
 unfold passengerTax at h
 split at h <;> try contradiction
 simp only [independent_retail_bases,Except.map] at h
 grind

def cityPassenger (mpg10 : Nat) : PassengerInvoice :=
 ⟨automobile mpg10,⟨2025,7,1⟩,.verifiedCity "Los Angeles" "Los Angeles",5000000,true⟩
end TaxLaw.RetailTransactionsLaw
