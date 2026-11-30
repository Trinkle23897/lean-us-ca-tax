import TaxLaw.CountyTaxpayerAdvocacy
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ManufacturedValuesQuestion where
  | ca5801 (facts : HomeTaxStatus)
  | ca5802 (facts : HomeRollEvent)
  | ca5803 (facts : HomeAppraisal)
  | ca5805 (facts : HomeTaxStatus)
  | ca5812 (facts : HomeRollEvent)
  | ca5813 (facts : MobileAnnualValue)
  | ca5814 (facts : MobileTitleChange)
  deriving Repr, ToJson, FromJson

def manufacturedValuesPlan : ManufacturedValuesQuestion → Plan RegionalEffect
  | .ca5801 x => homeTaxStatusRows "5801" x
  | .ca5802 x => homeBasisRows "5802" x
  | .ca5803 x => homeCashRows "5803" x
  | .ca5805 x => homeTaxStatusRows "5805" x
  | .ca5812 x => homeBasisRows "5812" x
  | .ca5813 x => yearlyHomeRows "5813" x
  | .ca5814 x => homeTransferRows "5814" x

abbrev manufacturedValuesRule := readPlan manufacturedValuesPlan
theorem manufacturedValues_cases (key : String) (x : ManufacturedValuesQuestion) (v : Judgments RegionalEffect) :
    resolve (manufacturedValuesRule key) x = some v ↔ permits (manufacturedValuesRule key) x v :=
  prescribed_effect _ _ _

inductive ManufacturedAdministrationQuestion where
  | ca5825 (facts : UnitWorks)
  | ca5830 (facts : SecuredUnit)
  | ca5831 (facts : AssessmentNotice)
  | ca5832 (facts : UnitClearance)
  deriving Repr, ToJson, FromJson

def manufacturedAdministrationPlan : ManufacturedAdministrationQuestion → Plan RegionalEffect
  | .ca5825 x => unitWorksRows "5825" x
  | .ca5830 x => securedUnitRows "5830" x
  | .ca5831 x => homeNoticeRows "5831" x
  | .ca5832 x => titleRows "5832" x

abbrev manufacturedAdministrationRule := readPlan manufacturedAdministrationPlan
theorem manufacturedAdministration_cases (key : String) (x : ManufacturedAdministrationQuestion) (v : Judgments RegionalEffect) :
    resolve (manufacturedAdministrationRule key) x = some v ↔ permits (manufacturedAdministrationRule key) x v :=
  prescribed_effect _ _ _

inductive AssessmentAdvocateQuestion where
  | ca5901 (facts : AssessmentAdvocacy)
  | ca5904 (facts : AssessmentAdvocacy)
  | ca5905 (facts : AssessmentAdvocacy)
  | ca5906 (facts : AssessmentAdvocacy)
  | ca5911 (facts : AssessmentAdvocacy)
  | ca5909 (facts : SpecialAssets.Request)
  deriving Repr, ToJson, FromJson

def assessmentAdvocatePlan : AssessmentAdvocateQuestion → Plan RegionalEffect
  | .ca5901 x => assessorAdvocacyRows "5901" x
  | .ca5904 x => assessorAdvocacyRows "5904" x
  | .ca5905 x => assessorAdvocacyRows "5905" x
  | .ca5906 x => assessorAdvocacyRows "5906" x
  | .ca5911 x => assessorAdvocacyRows "5911" x
  | .ca5909 x => propertyAdviceRows "5909" x

abbrev assessmentAdvocateRule := readPlan assessmentAdvocatePlan
theorem assessmentAdvocate_cases (key : String) (x : AssessmentAdvocateQuestion) (v : Judgments RegionalEffect) :
    resolve (assessmentAdvocateRule key) x = some v ↔ permits (assessmentAdvocateRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
