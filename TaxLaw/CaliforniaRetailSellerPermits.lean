import TaxLaw.RetailImportPresumptions
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RetailSellerLicensingQuestion where
  | ca6066 (facts : RetailTransactionsLaw.Applicant)
  | ca6066x3 (facts : CityApplicant)
  | ca6070x5 (facts : (RetailTransactionsLaw.PermitDenial × DenialMethod))
  | ca6071x1 (facts : Permits.Predecessor)
  | ca6072 (facts : (RetailTransactionsLaw.DormantSeller × California.Date × Observations))
  deriving Repr, ToJson, FromJson

def retailSellerLicensingPlan : RetailSellerLicensingQuestion → Plan RegionalEffect
  | .ca6066 x => permitApplicationRows "6066" x
  | .ca6066x3 x => localityPermitRows "6066.3" x
  | .ca6070x5 x => refusalProcedureRows "6070.5" x
  | .ca6071x1 x => predecessorPermitRows "6071.1" x
  | .ca6072 x => dormantPermitRows "6072" x

abbrev retailSellerLicensingRule := readPlan retailSellerLicensingPlan
theorem retailSellerLicensing_cases (key : String) (x : RetailSellerLicensingQuestion) (v : Judgments RegionalEffect) :
    resolve (retailSellerLicensingRule key) x = some v ↔ permits (retailSellerLicensingRule key) x v :=
  prescribed_effect _ _ _

inductive VendorEventsAndFarmSalesQuestion where
  | ca6073 (facts : Permits.Event)
  | ca6073x2 (facts : Permits.Event)
  | ca6074 (facts : RetailTransactionsLaw.TruckSupply)
  | ca6075 (facts : FeedMerchant)
  | ca6077 (facts : Permits.Flowers)
  | ca6358 (facts : FarmOutput)
  | ca6358x1 (facts : AgricultureFuel)
  | ca6358x5 (facts : (California.Date × Bool × Bool))
  deriving Repr, ToJson, FromJson

def vendorEventsAndFarmSalesPlan : VendorEventsAndFarmSalesQuestion → Plan RegionalEffect
  | .ca6073 x => showListingRows "6073" x
  | .ca6073x2 x => showListingRows "6073.2" x
  | .ca6074 x => truckListingRows "6074" x
  | .ca6075 x => hayPermitRows "6075" x
  | .ca6077 x => floristRows "6077" x
  | .ca6358 x => farmProductsRows "6358" x
  | .ca6358x1 x => biomassRows "6358.1" x
  | .ca6358x5 x => breedingStockRows "6358.5" x

abbrev vendorEventsAndFarmSalesRule := readPlan vendorEventsAndFarmSalesPlan
theorem vendorEventsAndFarmSales_cases (key : String) (x : VendorEventsAndFarmSalesQuestion) (v : Judgments RegionalEffect) :
    resolve (vendorEventsAndFarmSalesRule key) x = some v ↔ permits (vendorEventsAndFarmSalesRule key) x v :=
  prescribed_effect _ _ _

inductive RetailStockAndImportQuestion where
  | ca6094 (facts : RetailStockUse)
  | ca6094x5 (facts : PurchasedWithCertificate)
  | ca6243x1 (facts : RetailTransactionsLaw.SpecialLessor)
  | ca6244 (facts : RetailStockUse)
  | ca6247 (facts : RetailTransactionsLaw.OutsideDelivery)
  | ca6248 (facts : OutsidePurchase)
  deriving Repr, ToJson, FromJson

def retailStockAndImportPlan : RetailStockAndImportQuestion → Plan RegionalEffect
  | .ca6094 x => resaleStockRows "6094" x
  | .ca6094x5 x => certificateMisuseRows "6094.5" x
  | .ca6243x1 x => equipmentCertificateRows "6243.1" x
  | .ca6244 x => resaleStockRows "6244" x
  | .ca6247 x => outsideDeliveryRows "6247" x
  | .ca6248 x => articleImportRows "6248" x

abbrev retailStockAndImportRule := readPlan retailStockAndImportPlan
theorem retailStockAndImport_cases (key : String) (x : RetailStockAndImportQuestion) (v : Judgments RegionalEffect) :
    resolve (retailStockAndImportRule key) x = some v ↔ permits (retailStockAndImportRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
