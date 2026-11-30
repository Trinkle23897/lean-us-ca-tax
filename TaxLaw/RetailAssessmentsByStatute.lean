import TaxLaw.RetailTransactionsRules
import TaxLaw.TaxOnGoods
namespace TaxLaw.RetailTransactionsLaw
open Lean
def stated (code : Code) (x : Question) (response : Reply) :=
   consequence (ask code x)=.effect response

theorem stated_result (c : Code) (x : Question) (y : Reply) :
   stated c x y ↔ (findRule c x).result=some y := by
  change LiteralLaw.attach (program c) (some true) x = .effect y ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,ByText.Group.program,library,(findRule c x).correct y]

def marketSources : List Code := [.twoActivities,.marketTest,.marketRetailer,.transferred]

def onlineDecision (s : Checkout) (r : CheckoutResult) :=
 (∃ m, s.item.transactionAtFirstUse.platform=some m ∧
    let x := thisListing m
    stated .twoActivities (.covered x.platform) (.covered (coveredPlatform x.platform)) ∧
    stated .marketTest (.counted x) (.counted (countsForRegistration x)) ∧
    stated .marketRetailer (.collect x) (.collect r.collector) ∧
    stated .transferred (.errorShift x) (.errorShift (acceptedError x))) ∧
 r.duty.buyerUseOutstanding+s.item.transactionAtFirstUse.dischargedUseCents=r.duty.tax.netCents ∧
 Personal.calculate s.buyer = .ok r.household.income ∧
 PurchaseTax.file (actuals s r.duty)=.ok r.household ∧
 r.household.netTaxPlusReportedUse=r.household.income.netTax+r.household.reported

theorem state_collection_to_both_returns (s : Checkout) (r : CheckoutResult)
     (h : checkout s = .ok r) : onlineDecision s r := by
 obtain ⟨_,m,hm,_,who,returns⟩ := purchased_through_platform s r h
 obtain ⟨_,due,_,fed,ca,_⟩ := exactly_one_household_charge s r h
 refine ⟨⟨m,hm,?_,?_,?_,?_⟩,due,fed,returns,ca⟩
 all_goals apply (stated_result ..).mpr
 · rfl
 · rfl
 · rw [who];rfl
 · rfl

def vehicleReceipt (price retailTax producerTax : Nat) : GoodsLaw.Invoice :=
 ⟨{money:=price},none,false,
    [(.usRetailNonmanufacturer,retailTax),(.gasolineProductionOrImportOrOtherManufacturer false false false,producerTax)],
    ⟨0,false,false,0,false⟩,0,false,⟨0,false,false,false,false,false⟩,none,0,true⟩

def vehicleMeasure (price retailTax producerTax : Nat) :=
 let r := cfPrice price retailTax producerTax
 Shops.FiguresTax.mk 0 producerTax price 0 r r false

theorem both_price_rules (side : Bool) (price fed man : Nat) :
 GoodsLaw.Gives (GoodsLaw.RelevantBase side) (.countBasis (vehicleReceipt price fed man))
    (.countBasis (vehicleMeasure price fed man)) := by
 have value : GoodsLaw.basis side (vehicleReceipt price fed man)=some (vehicleMeasure price fed man) := by
    simp [GoodsLaw.basis,vehicleReceipt,GoodsLaw.documented,GoodsLaw.figures,Shops.validAccount,
       Shops.accounts,GoodsLaw.convertLine,Shops.excludedLevy,GoodsLaw.omitted,
       GoodsLaw.salesReimbursement,GoodsLaw.taxedEarlier,Retail.salePrice,Retail.freightExclusion,
       vehicleMeasure,independent_retail_bases,Nat.add_comm]
 cases side <;> rw [GoodsLaw.entered] <;> exact GoodsLaw.liftRule GoodsLaw.Reply.countBasis value

def vehicleSources : List Code :=
 [.heavySale,.heavyBase,.bodyExclusion,.tireRate,.highwayRubber,.publicService,.roadUse,.loadAndPeriod,
  .roadRelief,.fuelEconomy]

def truckDecision (x : TruckInvoice) (r : TruckTaxes) :=
 let f := x.sale.facts
 let p := regularPrice f.price
 stated .heavySale (.firstTruck x.sale) (.firstTruck r.firstRetailExcise) ∧
 stated .heavyBase (.firstParty f) (.firstParty (firstCharge f)) ∧
 stated .bodyExclusion (.design x.sale.design) (.design (taxFreeArticle x.sale.design)) ∧
 (∀ t ∈ x.sale.tiresSoldAndSubjectTo4051,
   stated .tireRate (.tireExcise t) (.tireExcise (currentTireTax t)) ∧
   stated .highwayRubber (.tireSpecs t.spec) (.tireSpecs (tireClass t.spec)) ∧
   stated .publicService (.serviceSale t) (.serviceSale (exclusiveService t))) ∧
 stated .roadUse (.highway x.road) (.highway r.highway) ∧
 stated .loadAndPeriod (.weight x.road.weight) (.weight (taxableWeight x.road.weight)) ∧
 stated .roadRelief (.highway x.road) (.highway r.highway) ∧
 GoodsLaw.Gives .grossReceipts (.countBasis (vehicleReceipt p (federalRetailCents x.sale) 0))
              (.countBasis (vehicleMeasure p (federalRetailCents x.sale) 0)) ∧
 (stateTruckSale x).priceCents=p ∧ California.Sales.compute (stateTruckSale x)=.ok r.stateAndDistrict ∧
 r.saleAndPeriodLiabilitiesCents = federalRetailCents x.sale + r.stateAndDistrict.netCents +
   r.highway.statutoryFinalCents

theorem truck_in_both_codes (x : TruckInvoice) (r : TruckTaxes)
   (h : truckInvoice x = .ok r) : truckDecision x r := by
 obtain ⟨_,base,us,ca,road,_,total⟩ := first_sale_plus_period x r h
 refine ⟨?_,?_,?_,?_,?_,?_,?_,both_price_rules true _ _ _,base,ca,total⟩
 · rw [stated_result,us];rfl
 · rw [stated_result];rfl
 · rw [stated_result];rfl
 · intro t _
   refine ⟨?_,?_,?_⟩ <;> rw [stated_result] <;> rfl
 · rw [stated_result];exact congrArg (Option.map Reply.highway) road
 · rw [stated_result];rfl
 · rw [stated_result];exact congrArg (Option.map Reply.highway) road

def passengerDecision (x : PassengerInvoice) (t : Nat) (r : California.Sales.Receipt) :=
 stated .fuelEconomy (.guzzler x.car) (.guzzler (guzzler x.car)) ∧
 GoodsLaw.Gives .grossReceipts (.countBasis (vehicleReceipt x.priceExclusiveOf4064 0 t))
              (.countBasis (vehicleMeasure x.priceExclusiveOf4064 0 t)) ∧
 t=100*guzzler x.car ∧ California.Sales.compute
      ⟨x.sale,x.registrationPlace,.retailSale,x.priceExclusiveOf4064+t,.ordinary,0⟩=.ok r

theorem passenger_in_both_codes (x : PassengerInvoice) (t : Nat) (r : California.Sales.Receipt)
   (h : passengerTax x = .ok (t,r)) : passengerDecision x t r := by
 refine ⟨?_,both_price_rules true _ _ _,passed_manufacturer_tax x t r h⟩
 rw [stated_result];rfl
end TaxLaw.RetailTransactionsLaw
