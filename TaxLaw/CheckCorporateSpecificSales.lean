import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.SocietyExchange
import TaxLaw.AlterationServices
import TaxLaw.SpecialMerchandise

namespace TaxLaw.CheckCorporate
open StatutoryCheck

def artworkGap := "Actors, product, purpose, transfer and price of the work"
def composedType := established artworkGap GoodsLaw.assembly_not_covered ⟨false,true,.impressedMat⟩
def studioPool := established artworkGap GoodsLaw.for_member_only ⟨2,true,true,false⟩

def portraits := established "Reconcile the fee contingency and both counts with originals produced"
  GoodsLaw.two_eighty_percent_tests ⟨true,true,3,5,4,4⟩
def productionRights := established artworkGap GoodsLaw.qualified_film
  ⟨true,true,false,true,false,true,false,true,false,true⟩

def petPlacement := established "Welfare purposes, §23701d status, pet and associated charges"
  GoodsLaw.including_services ⟨false,true,true,true,3000,1200⟩

def publicPark : Shops.Zoo := ⟨false,true,false⟩
def memberPark : Shops.Zoo := ⟨false,false,true⟩
def zooVisit : GoodsLaw.ZooTransfer := ⟨some 2,false,publicPark,memberPark,true,true,true⟩
def wildlife (k : GoodsLaw.AnimalAct) (q : GoodsLaw.ZooTransfer) :=
  established "Species listing, type of society, transaction, retailer and local use"
    (GoodsLaw.parties_on_either_side k) q

def protectedTransfer := wildlife .excludedTransfer zooVisit
def parkExemption := wildlife .bothExempt {zooVisit with buyer := publicPark,tradeOrExchange := false}
def localRetailerUse := wildlife .retailerOwes zooVisit

theorem duty_despite_excluded_exchange :
    GoodsLaw.zoological .excludedTransfer zooVisit ∧ GoodsLaw.zoological .retailerOwes zooVisit ∧
    ¬GoodsLaw.zoological .bothExempt zooVisit := by decide +kernel

def careConsumer (p : GoodsLaw.Practice) (a : GoodsLaw.Provider) (item : GoodsLaw.Item) :=
  established "License or registration, product, professional use and disposition"
    (GoodsLaw.specific_product_only p) ⟨a,true,item,true,true,false⟩

def eyeMaterials := careConsumer .eye .pharmacist (.ophthalmic true)
def veterinaryGoods := careConsumer .vet .veterinarian (.animalMedication (.soap true))
def supplements := careConsumer .chiropractic .chiropractor .supplement
def inlays := careConsumer .foot .podiatrist .prostheticFootOrInlay
def hearing := careConsumer .hearing .hearingAidDispenser .hearingAid
def transitGoods := established "Government Code Article 4 passenger-transport sale and leaseback"
    (GoodsLaw.specific_product_only .transit) ⟨.dot,false,.passengerTransportVehicle,false,false,true⟩

def photographicSupplies := established "Production and diagnostic or cosmetic purpose"
  GoodsLaw.imaging_materials ⟨true,true,false⟩

def laundryPeriod : List GoodsLaw.Services :=
  [⟨.alter,20000⟩,⟨.waterDetergentVaporOrSteamGarmentCleaning,75000⟩,⟨.pressOrRestore,5000⟩]
def alterationSales := established "Positive and complete receipts for both percentage tests"
  GoodsLaw.alteration_and_other_sales ⟨true,false,false,laundryPeriod,laundryPeriod,true,true,1800⟩

def vendingReceipts := established "Operator, installation, type of goods and exchange disposition"
  GoodsLaw.named_exchange ⟨.navy,true,true,true,true,none,false,100000⟩

end TaxLaw.CheckCorporate
