import TaxLaw.RetailConsumerGuardrails
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RetailInvoiceMeasureQuestion where
  | ca6011 (facts : GrossMeasure)
  | ca6012 (facts : GrossMeasure)
  | ca6245x5 (facts : JointCondition.ManufacturerTax)
  deriving Repr, ToJson, FromJson

def retailInvoiceMeasurePlan : RetailInvoiceMeasureQuestion → Plan RegionalEffect
  | .ca6011 x => grossMeasureRows "6011" x
  | .ca6012 x => grossMeasureRows "6012" x
  | .ca6245x5 x => purchaseFuelCertificateRows "6245.5" x

abbrev retailInvoiceMeasureRule := readPlan retailInvoiceMeasurePlan
theorem retailInvoiceMeasure_cases (key : String) (x : RetailInvoiceMeasureQuestion) (v : Judgments RegionalEffect) :
    resolve (retailInvoiceMeasureRule key) x = some v ↔ permits (retailInvoiceMeasureRule key) x v :=
  prescribed_effect _ _ _

inductive RecognizedTransferExceptionsQuestion where
  | ca6010x3 (facts : GoodsLaw.Printing)
  | ca6010x30 (facts : Shops.Portraits)
  | ca6010x50 (facts : GoodsLaw.ZooTransfer)
  | ca6010x6 (facts : (GoodsLaw.Film × FilmDelivery))
  | ca6010x65 (facts : Shops.SaleBack)
  | ca6010x8v20252116 (facts : Shops.Project)
  | ca6010x8v20252117 (facts : Shops.Project)
  | ca6010x10 (facts : (California.Date × Shops.Pollution))
  | ca6010x15 (facts : Shops.Pawn)
  deriving Repr, ToJson, FromJson

def recognizedTransferExceptionsPlan : RecognizedTransferExceptionsQuestion → Plan RegionalEffect
  | .ca6010x3 x => printTransferRows "6010.3" x
  | .ca6010x30 x => drawingRows "6010.30" x
  | .ca6010x50 x => zooTransferRows "6010.50" x
  | .ca6010x6 x => screenTransferRows "6010.6" x
  | .ca6010x65 x => backsRows "6010.65" x
  | .ca6010x8v20252116 x => projectLeaseRows "CA:6010.8@RTC6010.8.20252116" false x
  | .ca6010x8v20252117 x => projectLeaseRows "CA:6010.8@RTC6010.8.20252117" true x
  | .ca6010x10 x => pollutionProjectRows "6010.10" x
  | .ca6010x15 x => pawnRows "6010.15" x

abbrev recognizedTransferExceptionsRule := readPlan recognizedTransferExceptionsPlan
theorem recognizedTransferExceptions_cases (key : String) (x : RecognizedTransferExceptionsQuestion) (v : Judgments RegionalEffect) :
    resolve (recognizedTransferExceptionsRule key) x = some v ↔ permits (recognizedTransferExceptionsRule key) x v :=
  prescribed_effect _ _ _

inductive SpecialRetailConsumersQuestion where
  | ca6018 (facts : GoodsLaw.Visit)
  | ca6018x1 (facts : GoodsLaw.Visit)
  | ca6018x10 (facts : (GoodsLaw.Volunteer × Nat))
  | ca6018x2 (facts : HistoricalVendorClaim)
  | ca6018x6 (facts : GoodsLaw.Cleaner)
  deriving Repr, ToJson, FromJson

def specialRetailConsumersPlan : SpecialRetailConsumersQuestion → Plan RegionalEffect
  | .ca6018 x => healthProviderRows "6018" x
  | .ca6018x1 x => healthProviderRows "6018.1" x
  | .ca6018x10 x => volunteerSalesRows "6018.10" x
  | .ca6018x2 x => veteranRefundRows "6018.2" x
  | .ca6018x6 x => cleaningSalesRows "6018.6" x

abbrev specialRetailConsumersRule := readPlan specialRetailConsumersPlan
theorem specialRetailConsumers_cases (key : String) (x : SpecialRetailConsumersQuestion) (v : Judgments RegionalEffect) :
    resolve (specialRetailConsumersRule key) x = some v ↔ permits (specialRetailConsumersRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
