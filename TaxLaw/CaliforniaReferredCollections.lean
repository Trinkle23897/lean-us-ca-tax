import TaxLaw.ReferredVehicleCharges
import TaxLaw.CourtDebtProceeds
import TaxLaw.BusinessGrantRecapture
import TaxLaw.CalSaversCollection
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DmvReferredChargesQuestion where
  | ca10878 (facts : ReferredVehicles)
  deriving Repr, ToJson, FromJson

def dmvReferredChargesPlan : DmvReferredChargesQuestion → Plan Effect
  | .ca10878 x => referredVehicleRows "10878" x

abbrev dmvReferredChargesRule := readPlan dmvReferredChargesPlan
theorem dmvReferredCharges_cases (key : String) (x : DmvReferredChargesQuestion) (v : Judgments Effect) :
    resolve (dmvReferredChargesRule key) x = some v ↔ permits (dmvReferredChargesRule key) x v :=
  prescribed_effect _ _ _

inductive CriminalCourtReferralsQuestion where
  | ca19280 (facts : CriminalReferral)
  deriving Repr, ToJson, FromJson

def criminalCourtReferralsPlan : CriminalCourtReferralsQuestion → Plan Effect
  | .ca19280 x => courtReferralRows "19280" x

abbrev criminalCourtReferralsRule := readPlan criminalCourtReferralsPlan
theorem criminalCourtReferrals_cases (key : String) (x : CriminalCourtReferralsQuestion) (v : Judgments Effect) :
    resolve (criminalCourtReferralsRule key) x = some v ↔ permits (criminalCourtReferralsRule key) x v :=
  prescribed_effect _ _ _

inductive CriminalCourtRulemakingQuestion where
  | ca19281 (facts : CourtCollectionRule)
  deriving Repr, ToJson, FromJson

def criminalCourtRulemakingPlan : CriminalCourtRulemakingQuestion → Plan Effect
  | .ca19281 x => courtGuidelineRows "19281" x

abbrev criminalCourtRulemakingRule := readPlan criminalCourtRulemakingPlan
theorem criminalCourtRulemaking_cases (key : String) (x : CriminalCourtRulemakingQuestion) (v : Judgments Effect) :
    resolve (criminalCourtRulemakingRule key) x = some v ↔ permits (criminalCourtRulemakingRule key) x v :=
  prescribed_effect _ _ _

inductive CourtCollectionAccountsQuestion where
  | ca19282 (facts : CourtDistribution)
  deriving Repr, ToJson, FromJson

def courtCollectionAccountsPlan : CourtCollectionAccountsQuestion → Plan DistributionEffect
  | .ca19282 x => courtProceedsRows "19282" x

abbrev courtCollectionAccountsRule := readPlan courtCollectionAccountsPlan
theorem courtCollectionAccounts_cases (key : String) (x : CourtCollectionAccountsQuestion) (v : Judgments DistributionEffect) :
    resolve (courtCollectionAccountsRule key) x = some v ↔ permits (courtCollectionAccountsRule key) x v :=
  prescribed_effect _ _ _

inductive CalSaversPenaltiesQuestion where
  | ca19285 (facts : RetirementReferral)
  | ca19286 (facts : RetirementReferral)
  | ca19287 (facts : RetirementReferral)
  | ca19288 (facts : RetirementReferral)
  deriving Repr, ToJson, FromJson

def calSaversPenaltiesPlan : CalSaversPenaltiesQuestion → Plan Effect
  | .ca19285 x => calSaversRows "19285" x
  | .ca19286 x => calSaversRows "19286" x
  | .ca19287 x => calSaversRows "19287" x
  | .ca19288 x => calSaversRows "19288" x

abbrev calSaversPenaltiesRule := readPlan calSaversPenaltiesPlan
theorem calSaversPenalties_cases (key : String) (x : CalSaversPenaltiesQuestion) (v : Judgments Effect) :
    resolve (calSaversPenaltiesRule key) x = some v ↔ permits (calSaversPenaltiesRule key) x v :=
  prescribed_effect _ _ _

inductive BusinessGrantRepaymentQuestion where
  | ca19294 (facts : BusinessRecovery)
  | ca19295x1 (facts : BusinessRecovery)
  | ca19296 (facts : BusinessRecovery)
  | ca19297 (facts : BusinessRecovery)
  deriving Repr, ToJson, FromJson

def businessGrantRepaymentPlan : BusinessGrantRepaymentQuestion → Plan Effect
  | .ca19294 x => grantReferralRows "19294" x
  | .ca19295x1 x => grantReferralRows "19295.1" x
  | .ca19296 x => grantReferralRows "19296" x
  | .ca19297 x => grantReferralRows "19297" x

abbrev businessGrantRepaymentRule := readPlan businessGrantRepaymentPlan
theorem businessGrantRepayment_cases (key : String) (x : BusinessGrantRepaymentQuestion) (v : Judgments Effect) :
    resolve (businessGrantRepaymentRule key) x = some v ↔ permits (businessGrantRepaymentRule key) x v :=
  prescribed_effect _ _ _

inductive CompetesAdministrationQuestion where
  | ca19298 (facts : RecaptureAdministration)
  deriving Repr, ToJson, FromJson

def competesAdministrationPlan : CompetesAdministrationQuestion → Plan Effect
  | .ca19298 x => grantAgencyRows "19298" x

abbrev competesAdministrationRule := readPlan competesAdministrationPlan
theorem competesAdministration_cases (key : String) (x : CompetesAdministrationQuestion) (v : Judgments Effect) :
    resolve (competesAdministrationRule key) x = some v ↔ permits (competesAdministrationRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
