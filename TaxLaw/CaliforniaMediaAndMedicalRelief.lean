import TaxLaw.SpecifiedExemptionCertificates
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RetailMediaRightsQuestion where
  | ca6362x4 (facts : SoftwareRights)
  | ca6362x5 (facts : SaleExemptionsLaw.MasterSound)
  | ca6362x7 (facts : SerialEdition)
  | ca6362x8 (facts : SerialEdition)
  | ca6372 (facts : (SaleExemptionsLaw.ExportedRight × Bool))
  | ca6372x1 (facts : SoftwareRights)
  | ca6379x8 (facts : (Bool × Bool × Nat))
  | ca6406v196924 (facts : StateRetailOffset)
  | ca6406v20262318 (facts : StateRetailOffset)
  deriving Repr, ToJson, FromJson

def retailMediaRightsPlan : RetailMediaRightsQuestion → Plan RegionalEffect
  | .ca6362x4 x => softwareRightRows "6362.4" x
  | .ca6362x5 x => masterPriceRows "6362.5" x
  | .ca6362x7 x => printedIssueRows "6362.7" x
  | .ca6362x8 x => printedIssueRows "6362.8" x
  | .ca6372 x => offshoreSoftwareRows "6372" x
  | .ca6372x1 x => softwareRightRows "6372.1" x
  | .ca6379x8 x => mailDirectoryRows "6379.8" x
  | .ca6406v196924 x => retailOffsetRows "CA:6406@RTC6406.196924" false x
  | .ca6406v20262318 x => retailOffsetRows "CA:6406@RTC6406.20262318" true x

abbrev retailMediaRightsRule := readPlan retailMediaRightsPlan
theorem retailMediaRights_cases (key : String) (x : RetailMediaRightsQuestion) (v : Judgments RegionalEffect) :
    resolve (retailMediaRightsRule key) x = some v ↔ permits (retailMediaRightsRule key) x v :=
  prescribed_effect _ _ _

inductive HealthAndCareSalesQuestion where
  | ca6363x10 (facts : SaleExemptionsLaw.PersonalItem)
  | ca6364x5 (facts : (BloodArticle × Bool))
  | ca6369 (facts : MedicalSale)
  | ca6369x4 (facts : SaleExemptionsLaw.AdaptedCar)
  | ca6369x6 (facts : Products.Medical)
  | ca6370x2 (facts : LactationProgram)
  | ca6371 (facts : Products.Medical)
  | ca6414 (facts : SaleExemptionsLaw.PatientDonation)
  deriving Repr, ToJson, FromJson

def healthAndCareSalesPlan : HealthAndCareSalesQuestion → Plan RegionalEffect
  | .ca6363x10 x => menstrualRows "6363.10" x
  | .ca6364x5 x => bloodContainerRows "6364.5" x
  | .ca6369 x => medicineSaleRows "6369" x
  | .ca6369x4 x => vehicleAdaptRows "6369.4" x
  | .ca6369x6 x => medicalIDRows "6369.6" x
  | .ca6370x2 x => nursingKitRows "6370.2" x
  | .ca6371 x => medicalIDRows "6371" x
  | .ca6414 x => patientGiftRows "6414" x

abbrev healthAndCareSalesRule := readPlan healthAndCareSalesPlan
theorem healthAndCareSales_cases (key : String) (x : HealthAndCareSalesQuestion) (v : Judgments RegionalEffect) :
    resolve (healthAndCareSalesRule key) x = some v ↔ permits (healthAndCareSalesRule key) x v :=
  prescribed_effect _ _ _

inductive ExemptPurposeCertificatesQuestion where
  | ca6369x7 (facts : MilitaryConstruction)
  | ca6421 (facts : PurposeCertificate)
  | ca6423 (facts : FuelRefundClaim)
  deriving Repr, ToJson, FromJson

def exemptPurposeCertificatesPlan : ExemptPurposeCertificatesQuestion → Plan RegionalEffect
  | .ca6369x7 x => veteransBuildingRows "6369.7" x
  | .ca6421 x => differentUseRows "6421" x
  | .ca6423 x => fuelExciseClaimRows "6423" x

abbrev exemptPurposeCertificatesRule := readPlan exemptPurposeCertificatesPlan
theorem exemptPurposeCertificates_cases (key : String) (x : ExemptPurposeCertificatesQuestion) (v : Judgments RegionalEffect) :
    resolve (exemptPurposeCertificatesRule key) x = some v ↔ permits (exemptPurposeCertificatesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
