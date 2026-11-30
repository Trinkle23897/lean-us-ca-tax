import TaxLaw.ExciseReimbursement
import TaxLaw.ExciseWelfareRelease
import TaxLaw.ExciseReliance
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ExciseAgreementQuestion where
  | ca30354 (facts : ExciseInstallment)
  | ca32389 (facts : ExciseInstallment)
  | ca43448 (facts : ExciseInstallment)
  | ca60493 (facts : ExciseInstallment)
  | ca9033 (facts : ExciseInstallment)
  | ca11253 (facts : ExciseInstallment)
  | ca38504 (facts : ExciseInstallment)
  | ca40167 (facts : ExciseInstallment)
  | ca41127x6 (facts : ExciseInstallment)
  | ca45609 (facts : ExciseInstallment)
  | ca46464 (facts : ExciseInstallment)
  | ca50138x6 (facts : ExciseInstallment)
  | ca55209 (facts : ExciseInstallment)
  deriving Repr, ToJson, FromJson

def exciseAgreementPlan : ExciseAgreementQuestion → Plan Effect
  | .ca30354 x => planRows "30354" "30264" false .removesTermination x
  | .ca32389 x => planRows "32389" "32305" false .removesTermination x
  | .ca43448 x => planRows "43448" "43306" false .removesTermination x
  | .ca60493 x => planRows "60493" "60355" false .removesTermination x
  | .ca9033 x => planRows "9033" "8854" false .removesTermination x
  | .ca11253 x => planRows "11253" "11341" true .removesNotice x
  | .ca38504 x => planRows "38504" "38446" false .removesNotice x
  | .ca40167 x => planRows "40167" "40096" false .noException x
  | .ca41127x6 x => planRows "41127.6" "41090" false .removesTermination x
  | .ca45609 x => planRows "45609" "45306" false .removesTermination x
  | .ca46464 x => planRows "46464" "46356" false .removesTermination x
  | .ca50138x6 x => planRows "50138.6" "50119" false .removesTermination x
  | .ca55209 x => planRows "55209" "55086" false .removesTermination x

abbrev exciseAgreementRule := readPlan exciseAgreementPlan
theorem exciseAgreement_cases (key : String) (x : ExciseAgreementQuestion) (v : Judgments Effect) :
    resolve (exciseAgreementRule key) x = some v ↔ permits (exciseAgreementRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseRestoreQuestion where
  | ca32472x1 (facts : LevyGrounds)
  | ca40212x5 (facts : LevyGrounds)
  | ca43523x5 (facts : LevyGrounds)
  | ca45868x5 (facts : LevyGrounds)
  | ca60632x1 (facts : LevyGrounds)
  | ca9272x1 (facts : LevyGrounds)
  | ca46623x5 (facts : LevyGrounds)
  | ca50156x17 (facts : LevyGrounds)
  | ca55333x5 (facts : LevyGrounds)
  | ca11254 (facts : LevyGrounds)
  | ca38505 (facts : LevyGrounds)
  | ca30459x2A (facts : LevyGrounds)
  | ca41172x5 (facts : LevyGrounds)
  deriving Repr, ToJson, FromJson

def exciseRestorePlan : ExciseRestoreQuestion → Plan Effect
  | .ca32472x1 x => propertyRows "32472.1" "32389" "32474" x
  | .ca40212x5 x => propertyRows "40212.5" "40167" "40214" x
  | .ca43523x5 x => propertyRows "43523.5" "43448" "43525" x
  | .ca45868x5 x => propertyRows "45868.5" "45609" "45870" x
  | .ca60632x1 x => propertyRows "60632.1" "60493" "60633.1" x
  | .ca9272x1 x => propertyRows "9272.1" "9033" "9274" x
  | .ca46623x5 x => propertyRows "46623.5" "46464" "46625" x
  | .ca50156x17 x => propertyRows "50156.17" "50138.6" "50156.14" x
  | .ca55333x5 x => propertyRows "55333.5" "55209" "55335" x
  | .ca11254 x => propertyRows "11254" "11253" "" x
  | .ca38505 x => propertyRows "38505" "38504" "" x
  | .ca30459x2A x => propertyRows "30459.2A" "30354" "30459.4" x
  | .ca41172x5 x => propertyRows "41172.5" "41127.5" "41174" x

abbrev exciseRestoreRule := readPlan exciseRestorePlan
theorem exciseRestore_cases (key : String) (x : ExciseRestoreQuestion) (v : Judgments Effect) :
    resolve (exciseRestoreRule key) x = some v ↔ permits (exciseRestoreRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseErrorExpenseQuestion where
  | ca30459x4 (facts : ChargeClaim)
  | ca32474 (facts : ChargeClaim)
  | ca40214 (facts : ChargeClaim)
  | ca41174 (facts : ChargeClaim)
  | ca43525 (facts : ChargeClaim)
  | ca55335 (facts : ChargeClaim)
  | ca60633x1 (facts : ChargeClaim)
  | ca9274 (facts : ChargeClaim)
  | ca45870 (facts : ChargeClaim)
  | ca50156x14 (facts : ChargeClaim)
  | ca46625 (facts : ChargeClaim)
  deriving Repr, ToJson, FromJson

def exciseErrorExpensePlan : ExciseErrorExpenseQuestion → Plan Effect
  | .ca30459x4 x => bankClaimRows "30459.4" x
  | .ca32474 x => bankClaimRows "32474" x
  | .ca40214 x => bankClaimRows "40214" x
  | .ca41174 x => bankClaimRows "41174" x
  | .ca43525 x => bankClaimRows "43525" x
  | .ca55335 x => bankClaimRows "55335" x
  | .ca60633x1 x => bankClaimRows "60633.1" x
  | .ca9274 x => bankClaimRows "9274" x
  | .ca45870 x => bankClaimRows "45870" x
  | .ca50156x14 x => bankClaimRows "50156.14" x
  | .ca46625 x => bankClaimRows "46625" x

abbrev exciseErrorExpenseRule := readPlan exciseErrorExpensePlan
theorem exciseErrorExpense_cases (key : String) (x : ExciseErrorExpenseQuestion) (v : Judgments Effect) :
    resolve (exciseErrorExpenseRule key) x = some v ↔ permits (exciseErrorExpenseRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseHearingExpenseQuestion where
  | ca32469 (facts : HearingCosts)
  | ca40209 (facts : HearingCosts)
  | ca41169 (facts : HearingCosts)
  | ca8269 (facts : HearingCosts)
  | ca9269 (facts : HearingCosts)
  | ca11657 (facts : HearingCosts)
  | ca30458x9 (facts : HearingCosts)
  | ca38708 (facts : HearingCosts)
  | ca43520 (facts : HearingCosts)
  | ca45865 (facts : HearingCosts)
  | ca46620 (facts : HearingCosts)
  | ca50156x9 (facts : HearingCosts)
  | ca55330 (facts : HearingCosts)
  | ca60630 (facts : HearingCosts)
  deriving Repr, ToJson, FromJson

def exciseHearingExpensePlan : ExciseHearingExpenseQuestion → Plan Effect
  | .ca32469 x => hearingCostRows "32469" false false x
  | .ca40209 x => hearingCostRows "40209" false false x
  | .ca41169 x => hearingCostRows "41169" false false x
  | .ca8269 x => hearingCostRows "8269" false false x
  | .ca9269 x => hearingCostRows "9269" false false x
  | .ca11657 x => hearingCostRows "11657" true false x
  | .ca30458x9 x => hearingCostRows "30458.9" false true x
  | .ca38708 x => hearingCostRows "38708" true false x
  | .ca43520 x => hearingCostRows "43520" false false x
  | .ca45865 x => hearingCostRows "45865" false false x
  | .ca46620 x => hearingCostRows "46620" false false x
  | .ca50156x9 x => hearingCostRows "50156.9" false false x
  | .ca55330 x => hearingCostRows "55330" false false x
  | .ca60630 x => hearingCostRows "60630" false false x

abbrev exciseHearingExpenseRule := readPlan exciseHearingExpensePlan
theorem exciseHearingExpense_cases (key : String) (x : ExciseHearingExpenseQuestion) (v : Judgments Effect) :
    resolve (exciseHearingExpenseRule key) x = some v ↔ permits (exciseHearingExpenseRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseRecklessInjuryQuestion where
  | ca32476 (facts : OfficialInjury)
  | ca40216 (facts : OfficialInjury)
  | ca8277 (facts : OfficialInjury)
  | ca9277 (facts : OfficialInjury)
  | ca30459x7 (facts : OfficialInjury)
  | ca41176 (facts : OfficialInjury)
  | ca43527 (facts : OfficialInjury)
  | ca45872 (facts : OfficialInjury)
  | ca46627 (facts : OfficialInjury)
  | ca50156x16 (facts : OfficialInjury)
  | ca55337 (facts : OfficialInjury)
  | ca60635 (facts : OfficialInjury)
  deriving Repr, ToJson, FromJson

def exciseRecklessInjuryPlan : ExciseRecklessInjuryQuestion → Plan Effect
  | .ca32476 x => damagesRows "32476" "tax" x
  | .ca40216 x => damagesRows "40216" "tax" x
  | .ca8277 x => damagesRows "8277" "tax" x
  | .ca9277 x => damagesRows "9277" "tax" x
  | .ca30459x7 x => damagesRows "30459.7" "tax" x
  | .ca41176 x => damagesRows "41176" "surcharge" x
  | .ca43527 x => damagesRows "43527" "tax" x
  | .ca45872 x => damagesRows "45872" "tax" x
  | .ca46627 x => damagesRows "46627" "fee" x
  | .ca50156x16 x => damagesRows "50156.16" "tax" x
  | .ca55337 x => damagesRows "55337" "tax" x
  | .ca60635 x => damagesRows "60635" "tax" x

abbrev exciseRecklessInjuryRule := readPlan exciseRecklessInjuryPlan
theorem exciseRecklessInjury_cases (key : String) (x : ExciseRecklessInjuryQuestion) (v : Judgments Effect) :
    resolve (exciseRecklessInjuryRule key) x = some v ↔ permits (exciseRecklessInjuryRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseAdvocateReleaseQuestion where
  | ca41172 (facts : LevyRelease)
  | ca43523 (facts : LevyRelease)
  | ca9272 (facts : LevyRelease)
  | ca30459x2 (facts : LevyRelease)
  | ca32472 (facts : LevyRelease)
  | ca40212 (facts : LevyRelease)
  | ca45868 (facts : LevyRelease)
  | ca46623 (facts : LevyRelease)
  | ca50156x12 (facts : LevyRelease)
  | ca55333 (facts : LevyRelease)
  | ca60632 (facts : LevyRelease)
  | ca8272 (facts : LevyRelease)
  deriving Repr, ToJson, FromJson

def exciseAdvocateReleasePlan : ExciseAdvocateReleaseQuestion → Plan Effect
  | .ca41172 x => releaseRows "41172" "CDTFA" x
  | .ca43523 x => releaseRows "43523" "CDTFA" x
  | .ca9272 x => releaseRows "9272" "CDTFA" x
  | .ca30459x2 x => releaseRows "30459.2" "CDTFA" x
  | .ca32472 x => releaseRows "32472" "State Board of Equalization" x
  | .ca40212 x => releaseRows "40212" "CDTFA" x
  | .ca45868 x => releaseRows "45868" "CDTFA" x
  | .ca46623 x => releaseRows "46623" "CDTFA" x
  | .ca50156x12 x => releaseRows "50156.12" "CDTFA" x
  | .ca55333 x => releaseRows "55333" "CDTFA" x
  | .ca60632 x => releaseRows "60632" "CDTFA" x
  | .ca8272 x => releaseRows "8272" "Controller" x

abbrev exciseAdvocateReleaseRule := readPlan exciseAdvocateReleasePlan
theorem exciseAdvocateRelease_cases (key : String) (x : ExciseAdvocateReleaseQuestion) (v : Judgments Effect) :
    resolve (exciseAdvocateReleaseRule key) x = some v ↔ permits (exciseAdvocateReleaseRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseEmployeeDelayQuestion where
  | ca30283x5 (facts : StaffDelay)
  | ca32256x5 (facts : StaffDelay)
  | ca43158x5 (facts : StaffDelay)
  | ca60212 (facts : StaffDelay)
  | ca8878x5 (facts : StaffDelay)
  | ca45156x5 (facts : StaffDelay)
  | ca50112x4 (facts : StaffDelay)
  | ca55046 (facts : StaffDelay)
  | ca11409 (facts : StaffDelay)
  | ca38455 (facts : StaffDelay)
  | ca40103x5 (facts : StaffDelay)
  | ca41097x5 (facts : StaffDelay)
  | ca46157x5 (facts : StaffDelay)
  | ca7658x1 (facts : StaffDelay)
  deriving Repr, ToJson, FromJson

def exciseEmployeeDelayPlan : ExciseEmployeeDelayQuestion → Plan Effect
  | .ca30283x5 x => employeeErrorRows "30283.5" false x
  | .ca32256x5 x => employeeErrorRows "32256.5" false x
  | .ca43158x5 x => employeeErrorRows "43158.5" false x
  | .ca60212 x => employeeErrorRows "60212" false x
  | .ca8878x5 x => employeeErrorRows "8878.5" false x
  | .ca45156x5 x => employeeErrorRows "45156.5" false x
  | .ca50112x4 x => employeeErrorRows "50112.4" false x
  | .ca55046 x => employeeErrorRows "55046" false x
  | .ca11409 x => employeeErrorRows "11409" true x
  | .ca38455 x => employeeErrorRows "38455" true x
  | .ca40103x5 x => employeeErrorRows "40103.5" false x
  | .ca41097x5 x => employeeErrorRows "41097.5" false x
  | .ca46157x5 x => employeeErrorRows "46157.5" false x
  | .ca7658x1 x => employeeErrorRows "7658.1" false x

abbrev exciseEmployeeDelayRule := readPlan exciseEmployeeDelayPlan
theorem exciseEmployeeDelay_cases (key : String) (x : ExciseEmployeeDelayQuestion) (v : Judgments Effect) :
    resolve (exciseEmployeeDelayRule key) x = some v ↔ permits (exciseEmployeeDelayRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseWrittenRelianceQuestion where
  | ca45157 (facts : WrittenReliance)
  | ca46158 (facts : WrittenReliance)
  | ca50112x5 (facts : WrittenReliance)
  | ca55045 (facts : WrittenReliance)
  | ca32257 (facts : WrittenReliance)
  | ca38454 (facts : WrittenReliance)
  | ca7657x1 (facts : WrittenReliance)
  | ca11408 (facts : WrittenReliance)
  | ca30284 (facts : WrittenReliance)
  | ca40104 (facts : WrittenReliance)
  | ca41098 (facts : WrittenReliance)
  | ca43159 (facts : WrittenReliance)
  | ca60210 (facts : WrittenReliance)
  | ca8879 (facts : WrittenReliance)
  deriving Repr, ToJson, FromJson

def exciseWrittenReliancePlan : ExciseWrittenRelianceQuestion → Plan Effect
  | .ca45157 x => relianceRows "45157" "fee" [.report,.payment] x
  | .ca46158 x => relianceRows "46158" "fee" [.report,.payment] x
  | .ca50112x5 x => relianceRows "50112.5" "fee" [.report,.payment] x
  | .ca55045 x => relianceRows "55045" "fee" [.report,.payment] x
  | .ca32257 x => relianceRows "32257" "tax" [.taxReturn,.payment] x
  | .ca38454 x => relianceRows "38454" "tax" [.taxReturn,.payment] x
  | .ca7657x1 x => relianceRows "7657.1" "tax" [.taxReturn,.payment] x
  | .ca11408 x => relianceRows "11408" "tax" [.report,.payment] x
  | .ca30284 x => relianceRows "30284" "tax" [.report,.taxReturn,.payment] x
  | .ca40104 x => relianceRows "40104" "surcharge" [.taxReturn,.payment] x
  | .ca41098 x => relianceRows "41098" "surcharge" [.taxReturn,.payment] x
  | .ca43159 x => relianceRows "43159" "tax" [.taxReturn,.payment] x
  | .ca60210 x => relianceRows "60210" "tax" [.taxReturn,.payment] x
  | .ca8879 x => relianceRows "8879" "tax" [.taxReturn,.payment] x

abbrev exciseWrittenRelianceRule := readPlan exciseWrittenReliancePlan
theorem exciseWrittenReliance_cases (key : String) (x : ExciseWrittenRelianceQuestion) (v : Judgments Effect) :
    resolve (exciseWrittenRelianceRule key) x = some v ↔ permits (exciseWrittenRelianceRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseLicenseWarningQuestion where
  | ca30459x6 (facts : LicenseWarning)
  | ca60634 (facts : LicenseWarning)
  | ca8276 (facts : LicenseWarning)
  | ca9276 (facts : LicenseWarning)
  deriving Repr, ToJson, FromJson

def exciseLicenseWarningPlan : ExciseLicenseWarningQuestion → Plan Effect
  | .ca30459x6 x => licenseWarningRows "30459.6" "license" ["30144", "30148"] x
  | .ca60634 x => licenseWarningRows "60634" "license" ["60180", "60181"] x
  | .ca8276 x => licenseWarningRows "8276" "license" ["7507", "7508"] x
  | .ca9276 x => licenseWarningRows "9276" "permit" ["8704", "8714"] x

abbrev exciseLicenseWarningRule := readPlan exciseLicenseWarningPlan
theorem exciseLicenseWarning_cases (key : String) (x : ExciseLicenseWarningQuestion) (v : Judgments Effect) :
    resolve (exciseLicenseWarningRule key) x = some v ↔ permits (exciseLicenseWarningRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
