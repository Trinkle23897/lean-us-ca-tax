import TaxLaw.RegisteredRetailTransfers
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AdjustedRetailBasesQuestion where
  | ca6011x1 (facts : Shops.Cooperative)
  | ca6012x1 (facts : Shops.Cooperative)
  | ca6012x3v20253546 (facts : Shops.Cancellation)
  | ca6012x3v20253547 (facts : Shops.Cancellation)
  | ca6012x6 (facts : GoodsLaw.School)
  | ca6012x7 (facts : HousingPackage)
  deriving Repr, ToJson, FromJson

def adjustedRetailBasesPlan : AdjustedRetailBasesQuestion → Plan RegionalEffect
  | .ca6011x1 x => cooperativeRows "6011.1" x
  | .ca6012x1 x => cooperativeRows "6012.1" x
  | .ca6012x3v20253546 x => carReturnRows "CA:6012.3@RTC6012.3.20253546" false x
  | .ca6012x3v20253547 x => carReturnRows "CA:6012.3@RTC6012.3.20253547" true x
  | .ca6012x6 x => schoolBuildingRows "6012.6" x
  | .ca6012x7 x => packageRows "6012.7" x

abbrev adjustedRetailBasesRule := readPlan adjustedRetailBasesPlan
theorem adjustedRetailBases_cases (key : String) (x : AdjustedRetailBasesQuestion) (v : Judgments RegionalEffect) :
    resolve (adjustedRetailBasesRule key) x = some v ↔ permits (adjustedRetailBasesRule key) x v :=
  prescribed_effect _ _ _

inductive MobileRetailBasesQuestion where
  | ca6012x2 (facts : HomeGuideSale)
  | ca6012x8 (facts : ResidentialPurchase)
  | ca6012x9 (facts : ResidentialPurchase)
  | ca6276x1 (facts : HomeGuideSale)
  | ca6902x1 (facts : Procedure.MobileRefund)
  deriving Repr, ToJson, FromJson

def mobileRetailBasesPlan : MobileRetailBasesQuestion → Plan RegionalEffect
  | .ca6012x2 x => guideRows "6012.2" false x
  | .ca6012x8 x => residenceMeasureRows "6012.8" true x
  | .ca6012x9 x => residenceMeasureRows "6012.9" false x
  | .ca6276x1 x => guideRows "6276.1" true x
  | .ca6902x1 x => homeReimbursementRows "6902.1" x

abbrev mobileRetailBasesRule := readPlan mobileRetailBasesPlan
theorem mobileRetailBases_cases (key : String) (x : MobileRetailBasesQuestion) (v : Judgments RegionalEffect) :
    resolve (mobileRetailBasesRule key) x = some v ↔ permits (mobileRetailBasesRule key) x v :=
  prescribed_effect _ _ _

inductive RegisteredAssetSalesQuestion where
  | ca6092x5 (facts : VehicleAuctionProof)
  | ca6273 (facts : Transport.Watercraft)
  | ca6275 (facts : Transport.Transaction)
  | ca6277 (facts : Transport.LeaseEnd)
  | ca6282 (facts : Transport.Transaction)
  | ca6283 (facts : Transport.Transaction)
  | ca6285 (facts : Transport.Related)
  deriving Repr, ToJson, FromJson

def registeredAssetSalesPlan : RegisteredAssetSalesQuestion → Plan RegionalEffect
  | .ca6092x5 x => vehicleAuctionRows "6092.5" x
  | .ca6273 x => watercraftRows "6273" x
  | .ca6275 x => retailerAssetRows "6275" x
  | .ca6277 x => lesseeRows "6277" x
  | .ca6282 x => vehicleSaleRows "6282" x
  | .ca6283 x => vehicleSaleRows "6283" x
  | .ca6285 x => relatedAssetRows "6285" x

abbrev registeredAssetSalesRule := readPlan registeredAssetSalesPlan
theorem registeredAssetSales_cases (key : String) (x : RegisteredAssetSalesQuestion) (v : Judgments RegionalEffect) :
    resolve (registeredAssetSalesRule key) x = some v ↔ permits (registeredAssetSalesRule key) x v :=
  prescribed_effect _ _ _

inductive RegisteredAssetPaymentsQuestion where
  | ca6292 (facts : RetailTransactionsLaw.Filing)
  | ca6293 (facts : RetailTransactionsLaw.Filing)
  | ca6294 (facts : RetailTransactionsLaw.Filing)
  | ca6295 (facts : Registration.Submission)
  deriving Repr, ToJson, FromJson

def registeredAssetPaymentsPlan : RegisteredAssetPaymentsQuestion → Plan RegionalEffect
  | .ca6292 x => directUsePaymentRows "6292" .registered x
  | .ca6293 x => directUsePaymentRows "6293" .identified x
  | .ca6294 x => directUsePaymentRows "6294" .undocumented x
  | .ca6295 x => dealerSubmissionRows "6295" x

abbrev registeredAssetPaymentsRule := readPlan registeredAssetPaymentsPlan
theorem registeredAssetPayments_cases (key : String) (x : RegisteredAssetPaymentsQuestion) (v : Judgments RegionalEffect) :
    resolve (registeredAssetPaymentsRule key) x = some v ↔ permits (registeredAssetPaymentsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
