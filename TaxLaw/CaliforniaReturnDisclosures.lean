import TaxLaw.ControllerReturnAccess
import TaxLaw.HouseholdDataExchange
import TaxLaw.MunicipalTaxExchange
import TaxLaw.PersonnelReturnAccess
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IncomeRecordDefinitionsQuestion where
  | ca19549 (facts : StateReturnMaterial)
  | ca19543 (facts : BusinessInquiry)
  | ca19542x1 (facts : ReturnMisuse)
  deriving Repr, ToJson, FromJson

def incomeRecordDefinitionsPlan : IncomeRecordDefinitionsQuestion → Plan Effect
  | .ca19549 x => returnScopeRows "19549" x
  | .ca19543 x => businessInquiryRows "19543" x
  | .ca19542x1 x => returnMisuseRows "19542.1" x

abbrev incomeRecordDefinitionsRule := readPlan incomeRecordDefinitionsPlan
theorem incomeRecordDefinitions_cases (key : String) (x : IncomeRecordDefinitionsQuestion) (v : Judgments Effect) :
    resolve (incomeRecordDefinitionsRule key) x = some v ↔ permits (incomeRecordDefinitionsRule key) x v :=
  prescribed_effect _ _ _

inductive IncomeRecordsInProceedingsQuestion where
  | ca19545 (facts : CourtReturnEvidence)
  | ca19547 (facts : CourtReturnEvidence)
  | ca19556 (facts : PersonnelProceeding)
  deriving Repr, ToJson, FromJson

def incomeRecordsInProceedingsPlan : IncomeRecordsInProceedingsQuestion → Plan Effect
  | .ca19545 x => courtEvidenceRows "19545" x
  | .ca19547 x => courtEvidenceRows "19547" x
  | .ca19556 x => employeeRightsRows "19556" x

abbrev incomeRecordsInProceedingsRule := readPlan incomeRecordsInProceedingsPlan
theorem incomeRecordsInProceedings_cases (key : String) (x : IncomeRecordsInProceedingsQuestion) (v : Judgments Effect) :
    resolve (incomeRecordsInProceedingsRule key) x = some v ↔ permits (incomeRecordsInProceedingsRule key) x v :=
  prescribed_effect _ _ _

inductive SupplyChainDisclosureQuestion where
  | ca19547x5 (facts : RetailerReport)
  deriving Repr, ToJson, FromJson

def supplyChainDisclosurePlan : SupplyChainDisclosureQuestion → Plan Effect
  | .ca19547x5 x => retailerListRows "19547.5" x

abbrev supplyChainDisclosureRule := readPlan supplyChainDisclosurePlan
theorem supplyChainDisclosure_cases (key : String) (x : SupplyChainDisclosureQuestion) (v : Judgments Effect) :
    resolve (supplyChainDisclosureRule key) x = some v ↔ permits (supplyChainDisclosureRule key) x v :=
  prescribed_effect _ _ _

inductive TargetedLocationRecordsQuestion where
  | ca19548 (facts : ParentServiceRequest)
  | ca19550 (facts : AddressDemand)
  | ca19558 (facts : PensionExchange)
  deriving Repr, ToJson, FromJson

def targetedLocationRecordsPlan : TargetedLocationRecordsQuestion → Plan Effect
  | .ca19548 x => parentServiceRows "19548" x
  | .ca19550 x => justiceAddressRows "19550" x
  | .ca19558 x => pensionAccessRows "19558" x

abbrev targetedLocationRecordsRule := readPlan targetedLocationRecordsPlan
theorem targetedLocationRecords_cases (key : String) (x : TargetedLocationRecordsQuestion) (v : Judgments Effect) :
    resolve (targetedLocationRecordsRule key) x = some v ↔ permits (targetedLocationRecordsRule key) x v :=
  prescribed_effect _ _ _

inductive MeansVerificationRecordsQuestion where
  | ca19548x2 (facts : MeansVerification)
  | ca19548x3 (facts : MeansVerification)
  | ca19551x6 (facts : MeansVerification)
  deriving Repr, ToJson, FromJson

def meansVerificationRecordsPlan : MeansVerificationRecordsQuestion → Plan DisclosureAnswer
  | .ca19548x2 x => meansTestRows "19548.2" x
  | .ca19548x3 x => meansTestRows "19548.3" x
  | .ca19551x6 x => meansTestRows "19551.6" x

abbrev meansVerificationRecordsRule := readPlan meansVerificationRecordsPlan
theorem meansVerificationRecords_cases (key : String) (x : MeansVerificationRecordsQuestion) (v : Judgments DisclosureAnswer) :
    resolve (meansVerificationRecordsRule key) x = some v ↔ permits (meansVerificationRecordsRule key) x v :=
  prescribed_effect _ _ _

inductive BenefitTaxInformationQuestion where
  | ca19548x5 (facts : BenefitDisclosure)
  | ca19551x2 (facts : BenefitDisclosure)
  | ca19551x4 (facts : BenefitDisclosure)
  | ca19548x8 (facts : ExchangeNotification)
  | ca19548x9 (facts : ExchangeNotification)
  deriving Repr, ToJson, FromJson

def benefitTaxInformationPlan : BenefitTaxInformationQuestion → Plan Effect
  | .ca19548x5 x => benefitPurposeRows "19548.5" x
  | .ca19551x2 x => benefitPurposeRows "19551.2" x
  | .ca19551x4 x => benefitPurposeRows "19551.4" x
  | .ca19548x8 x => noticeExchangeRows "19548.8" x
  | .ca19548x9 x => noticeExchangeRows "19548.9" x

abbrev benefitTaxInformationRule := readPlan benefitTaxInformationPlan
theorem benefitTaxInformation_cases (key : String) (x : BenefitTaxInformationQuestion) (v : Judgments Effect) :
    resolve (benefitTaxInformationRule key) x = some v ↔ permits (benefitTaxInformationRule key) x v :=
  prescribed_effect _ _ _

inductive TaxAdministrationExchangeQuestion where
  | ca19551 (facts : TaxOfficialRequest)
  | ca19551x1 (facts : LocalTaxRecords)
  | ca19551x5 (facts : LocalTaxRecords)
  deriving Repr, ToJson, FromJson

def taxAdministrationExchangePlan : TaxAdministrationExchangeQuestion → Plan Effect
  | .ca19551 x => officialTaxRows "19551" x
  | .ca19551x1 x => municipalRecordRows "19551.1" x
  | .ca19551x5 x => municipalRecordRows "19551.5" x

abbrev taxAdministrationExchangeRule := readPlan taxAdministrationExchangePlan
theorem taxAdministrationExchange_cases (key : String) (x : TaxAdministrationExchangeQuestion) (v : Judgments Effect) :
    resolve (taxAdministrationExchangeRule key) x = some v ↔ permits (taxAdministrationExchangeRule key) x v :=
  prescribed_effect _ _ _

inductive PublicAssistanceDataQuestion where
  | ca19553 (facts : AidEligibilityRequest)
  | ca19555 (facts : UnearnedIncomeMatch)
  | ca19557 (facts : StudentExchange)
  deriving Repr, ToJson, FromJson

def publicAssistanceDataPlan : PublicAssistanceDataQuestion → Plan Effect
  | .ca19553 x => socialInspectionRows "19553" x
  | .ca19555 x => aidMatchRows "19555" x
  | .ca19557 x => studentInformationRows "19557" x

abbrev publicAssistanceDataRule := readPlan publicAssistanceDataPlan
theorem publicAssistanceData_cases (key : String) (x : PublicAssistanceDataQuestion) (v : Judgments Effect) :
    resolve (publicAssistanceDataRule key) x = some v ↔ permits (publicAssistanceDataRule key) x v :=
  prescribed_effect _ _ _

inductive ControllerBusinessInformationQuestion where
  | ca19554 (facts : UnclaimedInformation)
  deriving Repr, ToJson, FromJson

def controllerBusinessInformationPlan : ControllerBusinessInformationQuestion → Plan Effect
  | .ca19554 x => unclaimedRecordsRows "19554" x

abbrev controllerBusinessInformationRule := readPlan controllerBusinessInformationPlan
theorem controllerBusinessInformation_cases (key : String) (x : ControllerBusinessInformationQuestion) (v : Judgments Effect) :
    resolve (controllerBusinessInformationRule key) x = some v ↔ permits (controllerBusinessInformationRule key) x v :=
  prescribed_effect _ _ _

inductive ReliefPaymentInformationQuestion where
  | ca19554x1 (facts : PaymentDistribution)
  | ca19554x2 (facts : PaymentDistribution)
  deriving Repr, ToJson, FromJson

def reliefPaymentInformationPlan : ReliefPaymentInformationQuestion → Plan Effect
  | .ca19554x1 x => paymentRecordsRows "19554.1" x
  | .ca19554x2 x => paymentRecordsRows "19554.2" x

abbrev reliefPaymentInformationRule := readPlan reliefPaymentInformationPlan
theorem reliefPaymentInformation_cases (key : String) (x : ReliefPaymentInformationQuestion) (v : Judgments Effect) :
    resolve (reliefPaymentInformationRule key) x = some v ↔ permits (reliefPaymentInformationRule key) x v :=
  prescribed_effect _ _ _

inductive PublicAndPrivateReturnAccessQuestion where
  | ca19560 (facts : ConservationCreditReport)
  | ca19561 (facts : OwnReturnCopy)
  | ca19565 (facts : OrganizationInspection)
  deriving Repr, ToJson, FromJson

def publicAndPrivateReturnAccessPlan : PublicAndPrivateReturnAccessQuestion → Plan Effect
  | .ca19560 x => wildlifeCreditRows "19560" x
  | .ca19561 x => returnCopyRows "19561" x
  | .ca19565 x => organizationPaperRows "19565" x

abbrev publicAndPrivateReturnAccessRule := readPlan publicAndPrivateReturnAccessPlan
theorem publicAndPrivateReturnAccess_cases (key : String) (x : PublicAndPrivateReturnAccessQuestion) (v : Judgments Effect) :
    resolve (publicAndPrivateReturnAccessRule key) x = some v ↔ permits (publicAndPrivateReturnAccessRule key) x v :=
  prescribed_effect _ _ _

inductive HighIncomeStatisticsQuestion where
  | ca19564 (facts : HighIncomeReport)
  deriving Repr, ToJson, FromJson

def highIncomeStatisticsPlan : HighIncomeStatisticsQuestion → Plan DisclosureAnswer
  | .ca19564 x => annualStatisticsRows "19564" x

abbrev highIncomeStatisticsRule := readPlan highIncomeStatisticsPlan
theorem highIncomeStatistics_cases (key : String) (x : HighIncomeStatisticsQuestion) (v : Judgments DisclosureAnswer) :
    resolve (highIncomeStatisticsRule key) x = some v ↔ permits (highIncomeStatisticsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
