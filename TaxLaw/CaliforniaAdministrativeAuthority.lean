import TaxLaw.FranchiseExaminationPowers
import TaxLaw.FiduciaryRecords
import TaxLaw.LicensingDisclosure
import TaxLaw.FederalPracticeOrders
import TaxLaw.FranchisePaymentPriority
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RulemakingAndReportsQuestion where
  | ca19503 (facts : BoardRetroactivity)
  | ca19522 (facts : FederalChangeReport)
  deriving Repr, ToJson, FromJson

def rulemakingAndReportsPlan : RulemakingAndReportsQuestion → Plan Effect
  | .ca19503 x => retroactivityRows "19503" x
  | .ca19522 x => legislativeConformityRows "19522" x

abbrev rulemakingAndReportsRule := readPlan rulemakingAndReportsPlan
theorem rulemakingAndReports_cases (key : String) (x : RulemakingAndReportsQuestion) (v : Judgments Effect) :
    resolve (rulemakingAndReportsRule key) x = some v ↔ permits (rulemakingAndReportsRule key) x v :=
  prescribed_effect _ _ _

inductive SubpoenasAndContactsQuestion where
  | ca19504 (facts : FranchiseInvestigation)
  | ca19504x5 (facts : SoftwareProceeding)
  | ca19504x7 (facts : StateContactCheck)
  deriving Repr, ToJson, FromJson

def subpoenasAndContactsPlan : SubpoenasAndContactsQuestion → Plan Effect
  | .ca19504 x => investigationRows "19504" x
  | .ca19504x5 x => softwareDemandRows "19504.5" x
  | .ca19504x7 x => contactRecordsRows "19504.7" x

abbrev subpoenasAndContactsRule := readPlan subpoenasAndContactsPlan
theorem subpoenasAndContacts_cases (key : String) (x : SubpoenasAndContactsQuestion) (v : Judgments Effect) :
    resolve (subpoenasAndContactsRule key) x = some v ↔ permits (subpoenasAndContactsRule key) x v :=
  prescribed_effect _ _ _

inductive FiduciaryAndRetirementRecordsQuestion where
  | ca19517 (facts : FiduciaryNoticeRequest)
  | ca19518 (facts : RetirementRecord)
  deriving Repr, ToJson, FromJson

def fiduciaryAndRetirementRecordsPlan : FiduciaryAndRetirementRecordsQuestion → Plan Effect
  | .ca19517 x => fiduciaryNoticeRows "19517" x
  | .ca19518 x => ownerPlanRows "19518" x

abbrev fiduciaryAndRetirementRecordsRule := readPlan fiduciaryAndRetirementRecordsPlan
theorem fiduciaryAndRetirementRecords_cases (key : String) (x : FiduciaryAndRetirementRecordsQuestion) (v : Judgments Effect) :
    resolve (fiduciaryAndRetirementRecordsRule key) x = some v ↔ permits (fiduciaryAndRetirementRecordsRule key) x v :=
  prescribed_effect _ _ _

inductive ProfessionalSanctionsQuestion where
  | ca19523 (facts : AppraisalOrder)
  | ca19523x5 (facts : PractitionerOrder)
  deriving Repr, ToJson, FromJson

def professionalSanctionsPlan : ProfessionalSanctionsQuestion → Plan Effect
  | .ca19523 x => appraisalOrderRows "19523" x
  | .ca19523x5 x => practitionerOrderRows "19523.5" x

abbrev professionalSanctionsRule := readPlan professionalSanctionsPlan
theorem professionalSanctions_cases (key : String) (x : ProfessionalSanctionsQuestion) (v : Judgments Effect) :
    resolve (professionalSanctionsRule key) x = some v ↔ permits (professionalSanctionsRule key) x v :=
  prescribed_effect _ _ _

inductive LicenseAndPublicationCostsQuestion where
  | ca19528 (facts : StateLicenseInformation)
  | ca19532 (facts : PublicationShipment)
  deriving Repr, ToJson, FromJson

def licenseAndPublicationCostsPlan : LicenseAndPublicationCostsQuestion → Plan Effect
  | .ca19528 x => licenseInformationRows "19528" x
  | .ca19532 x => publicationChargeRows "19532" x

abbrev licenseAndPublicationCostsRule := readPlan licenseAndPublicationCostsPlan
theorem licenseAndPublicationCosts_cases (key : String) (x : LicenseAndPublicationCostsQuestion) (v : Judgments Effect) :
    resolve (licenseAndPublicationCostsRule key) x = some v ↔ permits (licenseAndPublicationCostsRule key) x v :=
  prescribed_effect _ _ _

inductive DebtCollectionSequenceQuestion where
  | ca19533 (facts : FranchiseCollection)
  deriving Repr, ToJson, FromJson

def debtCollectionSequencePlan : DebtCollectionSequenceQuestion → Plan Effect
  | .ca19533 x => collectionPriorityRows "19533" x

abbrev debtCollectionSequenceRule := readPlan debtCollectionSequencePlan
theorem debtCollectionSequence_cases (key : String) (x : DebtCollectionSequenceQuestion) (v : Judgments Effect) :
    resolve (debtCollectionSequenceRule key) x = some v ↔ permits (debtCollectionSequenceRule key) x v :=
  prescribed_effect _ _ _

inductive SameYearRefundActionQuestion where
  | ca19802 (facts : TaxYearCase)
  deriving Repr, ToJson, FromJson

def sameYearRefundActionPlan : SameYearRefundActionQuestion → Plan Effect
  | .ca19802 x => priorDecisionRows "19802" x

abbrev sameYearRefundActionRule := readPlan sameYearRefundActionPlan
theorem sameYearRefundAction_cases (key : String) (x : SameYearRefundActionQuestion) (v : Judgments Effect) :
    resolve (sameYearRefundActionRule key) x = some v ↔ permits (sameYearRefundActionRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
