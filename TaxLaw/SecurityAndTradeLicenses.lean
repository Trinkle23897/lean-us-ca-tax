import TaxLaw.AlcoholTaxRegistration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ComplianceCollateralQuestion where
  | ca6701 (facts : SecurityAssessment)
  | ca38501 (facts : SecurityAssessment)
  | ca8951 (facts : SecurityAssessment)
  | ca43102 (facts : SecurityAssessment)
  | ca45102 (facts : SecurityAssessment)
  | ca46401 (facts : SecurityAssessment)
  | ca50108x2 (facts : SecurityAssessment)
  | ca55022 (facts : SecurityAssessment)
  | ca6480x7 (facts : SecurityAssessment)
  | ca32102 (facts : SecurityAssessment)
  | ca60401 (facts : SecurityAssessment)
  | ca7486 (facts : SecurityAssessment)
  | ca32103 (facts : SecurityAssessment)
  deriving Repr, ToJson, FromJson

def complianceCollateralPlan : ComplianceCollateralQuestion → Plan Effect
  | .ca6701 x => complianceSecurityRows "6701" "6486" x
  | .ca38501 x => complianceSecurityRows "38501" "38416" x
  | .ca8951 x => complianceSecurityRows "8951" "8781" x
  | .ca43102 x => complianceSecurityRows "43102" "43201" x
  | .ca45102 x => complianceSecurityRows "45102" "45201" x
  | .ca46401 x => complianceSecurityRows "46401" "46202" x
  | .ca50108x2 x => complianceSecurityRows "50108.2" "50113" x
  | .ca55022 x => complianceSecurityRows "55022" "55061" x
  | .ca6480x7 x => complianceSecurityRows "6480.7" "6486" x
  | .ca32102 x => complianceSecurityRows "32102" "32271" x
  | .ca60401 x => complianceSecurityRows "60401" "60311" x
  | .ca7486 x => complianceSecurityRows "7486" "7671" x
  | .ca32103 x => complianceSecurityRows "32103" "32271" x

abbrev complianceCollateralRule := readPlan complianceCollateralPlan
theorem complianceCollateral_cases (key : String) (x : ComplianceCollateralQuestion) (v : Judgments Effect) :
    resolve (complianceCollateralRule key) x = some v ↔ permits (complianceCollateralRule key) x v :=
  prescribed_effect _ _ _

inductive CollateralAtCessationQuestion where
  | ca6815 (facts : SecurityApplied)
  | ca38565 (facts : SecurityApplied)
  | ca8956 (facts : SecurityApplied)
  | ca7487 (facts : SecurityApplied)
  | ca60406 (facts : SecurityApplied)
  deriving Repr, ToJson, FromJson

def collateralAtCessationPlan : CollateralAtCessationQuestion → Plan Effect
  | .ca6815 x => appliedSecurityRows "6815" x
  | .ca38565 x => appliedSecurityRows "38565" x
  | .ca8956 x => appliedSecurityRows "8956" x
  | .ca7487 x => appliedSecurityRows "7487" x
  | .ca60406 x => appliedSecurityRows "60406" x

abbrev collateralAtCessationRule := readPlan collateralAtCessationPlan
theorem collateralAtCessation_cases (key : String) (x : CollateralAtCessationQuestion) (v : Judgments Effect) :
    resolve (collateralAtCessationRule key) x = some v ↔ permits (collateralAtCessationRule key) x v :=
  prescribed_effect _ _ _

inductive DeferredStampSecurityQuestion where
  | ca30142 (facts : StampSecurity)
  deriving Repr, ToJson, FromJson

def deferredStampSecurityPlan : DeferredStampSecurityQuestion → Plan Effect
  | .ca30142 x => distributorDepositRows "30142" x

abbrev deferredStampSecurityRule := readPlan deferredStampSecurityPlan
theorem deferredStampSecurity_cases (key : String) (x : DeferredStampSecurityQuestion) (v : Judgments Effect) :
    resolve (deferredStampSecurityRule key) x = some v ↔ permits (deferredStampSecurityRule key) x v :=
  prescribed_effect _ _ _

inductive RegulatedTradeBondsQuestion where
  | ca30143 (facts : BondTerms)
  | ca32104 (facts : BondTerms)
  | ca30146 (facts : TreasuryDeposit)
  | ca32106 (facts : TreasuryDeposit)
  | ca30144 (facts : BondDiscipline)
  | ca32107 (facts : BondDiscipline)
  deriving Repr, ToJson, FromJson

def regulatedTradeBondsPlan : RegulatedTradeBondsQuestion → Plan Effect
  | .ca30143 x => bondWithdrawalRows "30143" x
  | .ca32104 x => bondWithdrawalRows "32104" x
  | .ca30146 x => treasuryBondRows "30146" x
  | .ca32106 x => treasuryBondRows "32106" x
  | .ca30144 x => bondActionRows "30144" x
  | .ca32107 x => bondActionRows "32107" x

abbrev regulatedTradeBondsRule := readPlan regulatedTradeBondsPlan
theorem regulatedTradeBonds_cases (key : String) (x : RegulatedTradeBondsQuestion) (v : Judgments Effect) :
    resolve (regulatedTradeBondsRule key) x = some v ↔ permits (regulatedTradeBondsRule key) x v :=
  prescribed_effect _ _ _

inductive TobaccoLicenseQuestion where
  | ca30140 (facts : TobaccoOffice)
  | ca30140x1 (facts : TobaccoOffice)
  | ca30141 (facts : TobaccoOffice)
  | ca30147 (facts : TobaccoOffice)
  | ca30148 (facts : LicenseHearing)
  | ca30149 (facts : TobaccoOffice)
  | ca30151 (facts : TobaccoOffice)
  | ca30155 (facts : TobaccoOffice)
  | ca30156 (facts : TobaccoOffice)
  | ca30157 (facts : TobaccoOffice)
  | ca30158 (facts : LicenseHearing)
  | ca30159 (facts : TobaccoOffice)
  deriving Repr, ToJson, FromJson

def tobaccoLicensePlan : TobaccoLicenseQuestion → Plan Effect
  | .ca30140 x => tobaccoOfficeRows "30140" x
  | .ca30140x1 x => tobaccoOfficeRows "30140.1" x
  | .ca30141 x => tobaccoOfficeRows "30141" x
  | .ca30147 x => tobaccoOfficeRows "30147" x
  | .ca30148 x => licenseHearingRows "30148" x
  | .ca30149 x => tobaccoOfficeRows "30149" x
  | .ca30151 x => tobaccoOfficeRows "30151" x
  | .ca30155 x => tobaccoOfficeRows "30155" x
  | .ca30156 x => tobaccoOfficeRows "30156" x
  | .ca30157 x => tobaccoOfficeRows "30157" x
  | .ca30158 x => licenseHearingRows "30158" x
  | .ca30159 x => tobaccoOfficeRows "30159" x

abbrev tobaccoLicenseRule := readPlan tobaccoLicensePlan
theorem tobaccoLicense_cases (key : String) (x : TobaccoLicenseQuestion) (v : Judgments Effect) :
    resolve (tobaccoLicenseRule key) x = some v ↔ permits (tobaccoLicenseRule key) x v :=
  prescribed_effect _ _ _

inductive AlcoholTaxPermitsQuestion where
  | ca32101 (facts : AlcoholRegistration)
  | ca32109 (facts : AlcoholRegistration)
  | ca32110 (facts : AlcoholRegistration)
  | ca32111 (facts : AlcoholRegistration)
  deriving Repr, ToJson, FromJson

def alcoholTaxPermitsPlan : AlcoholTaxPermitsQuestion → Plan Effect
  | .ca32101 x => alcoholRegistrationRows "32101" x
  | .ca32109 x => alcoholRegistrationRows "32109" x
  | .ca32110 x => alcoholRegistrationRows "32110" x
  | .ca32111 x => alcoholRegistrationRows "32111" x

abbrev alcoholTaxPermitsRule := readPlan alcoholTaxPermitsPlan
theorem alcoholTaxPermits_cases (key : String) (x : AlcoholTaxPermitsQuestion) (v : Judgments Effect) :
    resolve (alcoholTaxPermitsRule key) x = some v ↔ permits (alcoholTaxPermitsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
