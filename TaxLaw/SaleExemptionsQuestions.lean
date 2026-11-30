import TaxLaw.SaleExemptionsTexts
import TaxLaw.ExchangeSalesReceipt
import TaxLaw.VendingRolesAndBasis
import TaxLaw.FoodServiceProviders
import TaxLaw.FoodFreightAndHygiene
import TaxLaw.YouthGroupPaperwork
import TaxLaw.DigitalCertificatesAndCredit
import TaxLaw.DevicesAndDispensing
import TaxLaw.MilkCollectionAndKits
import TaxLaw.CalFreshAllocation
import TaxLaw.CarrierReceiptsExemption
import TaxLaw.WatercraftPerformance
import TaxLaw.VehicleExportAffidavits
import TaxLaw.UnitedStatesPurchases
import TaxLaw.PublicCollectionsAndDisplay
import TaxLaw.InterstateSalesAndUses
import TaxLaw.MisuseOfRetailCertificates
import TaxLaw.HandCarriedPersonalImports
import TaxLaw.EducationalLoansAndDonations
import TaxLaw.HistoricContractIncreases
import TaxLaw.CleanVehicleGrant
import TaxLaw.RestoringEquipmentTax
import TaxLaw.ManufacturerReliefAdministration
import TaxLaw.GovernmentReliefMandates
namespace TaxLaw.SaleExemptionsLaw
open Lean
set_option maxHeartbeats 6700000
inductive Question where
 | remainder (facts : Basis)
 | commodity (facts : Products.Sector)
 | supply (facts : UtilitySupply)
 | basket (facts : Exchange)
 | inflation (facts : ThresholdUpdate)
 | flight (facts : AirDelivery)
 | metalReceipt (facts : CoinInvoice)
 | counter (facts : Dine.Counter)
 | meal (facts : Products.SpecialMeal)
 | facility (facts : ResidentOrder)
 | machine (facts : Products.Batch)
 | vendStatus (facts : Products.Batch)
 | freight (facts : PackedFreight)
 | hygiene (facts : PersonalItem)
 | charity (facts : Products.Seller)
 | maker (facts : Artwork)
 | league (facts : EventSale)
 | print (facts : Products.Publications)
 | press (facts : Products.Paper)
 | studio (facts : MasterSound)
 | exported (facts : ExportedRight)
 | offset (facts : MethodElection)
 | medical (facts : Products.Medical)
 | orthosis (facts : FootOrthosis)
 | adapted (facts : AdaptedCar)
 | gift (facts : MilitaryGift)
 | kit (facts : PumpOrder)
 | report (facts : ProgramReport)
 | nutrition (facts : Basket)
 | method (facts : Bool × Nat × Nat)
 | aircraft (facts : CarrierTransaction)
 | craft (facts : Products.WaterSale)
 | publicSale (facts : PublicSale)
 | truck (facts : Shops.ExportTruck)
 | form (facts : String)
 | art (facts : ArtCollection)
 | display (facts : GalleryGoods)
 | donation (facts : InKindDonation)
 | transfer (facts : Transfer)
 | loan (facts : Shops.Lend)
 | patient (facts : PatientDonation)
 | entries (facts : Shops.TwoTrips)
 | deviate (facts : Deviation)
 | declaration (facts : Shops.FuelCertificate)
 | orders (facts : ContractInvoice)
 | carAward (facts : CleanOrder)
 | measures (facts : CleanFindings)
 | asset (facts : Machinery)
 | removal (facts : ClaimRecord)
 | deficiency (facts : OldDeficiency)
 | transfers (facts : FiscalInputs)
 | agency (facts : FiscalQuestion)
 | building (facts : BuildingProject)
 deriving Repr,ToJson,FromJson
inductive Reply where
 | remainder (v : Nat)
 | commodity (v : Products.Effect)
 | supply (v : Bool × Bool)
 | basket (v : MetalBase)
 | inflation (v : Nat × Option Nat)
 | flight (v : CarrierDuties)
 | metalReceipt (v : California.Sales.Receipt)
 | counter (v : Dine.Claim)
 | meal (v : Products.Effect)
 | facility (v : Products.Effect)
 | machine (v : Products.Vendor)
 | vendStatus (v : Bool)
 | freight (v : Products.Effect)
 | hygiene (v : Bool)
 | charity (v : Products.Effect)
 | maker (v : Products.Effect)
 | league (v : Products.Effect)
 | print (v : Products.Effect)
 | press (v : Bool)
 | studio (v : Nat)
 | exported (v : ExportResult)
 | offset (v : Option GoodsLaw.Relief)
 | medical (v : Products.Effect)
 | orthosis (v : Bool)
 | adapted (v : Nat)
 | gift (v : SupplyLiability)
 | kit (v : Bool)
 | report (v : Bool)
 | nutrition (v : Allocation)
 | method (v : Nat)
 | aircraft (v : Bool)
 | craft (v : Products.Effect)
 | publicSale (v : GovernmentDecision)
 | truck (v : TruckExclusion)
 | form (v : Bool)
 | art (v : CollectionStatus)
 | display (v : Nat)
 | donation (v : Bool)
 | transfer (v : Products.Effect)
 | loan (v : Option (Nat × Nat))
 | patient (v : DonationStatus)
 | entries (v : Nat × Nat)
 | deviate (v : Bool × Option (Nat × Nat))
 | declaration (v : AssessedFuel)
 | orders (v : ContractRelief)
 | carAward (v : Products.Effect)
 | measures (v : Bool)
 | asset (v : RateLimit)
 | removal (v : Repayment)
 | deficiency (v : Bool × Nat × Nat)
 | transfers (v : TransfersDue)
 | agency (v : Power)
 | building (v : Bool)
 deriving Repr,ToJson,DecidableEq
end TaxLaw.SaleExemptionsLaw
