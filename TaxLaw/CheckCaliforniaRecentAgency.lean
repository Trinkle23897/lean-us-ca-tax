import TaxLaw.CheckCaliforniaService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

structure EducationDebt where
  taxableYearBegan : Nat
  dischargeYear : Nat
  expresslyPostsecondary : Bool
  madeInsuredOrGuaranteedByGovernmentOr25AInstitution : Bool
  privateEducationLoan : Bool
  sectionCOrganizationOrPrivateEducationLenderMadeLoan : Bool
  dischargedForServiceToThatOrganizationOrLender : Bool
  includibleDischargeCents : Nat
  deriving Repr, ToJson, FromJson


def debtRun (x : EducationDebt) : Outcome Nat :=
  ordinaryWhen (2021 ≤ x.taxableYearBegan && x.taxableYearBegan ≤ 2025 &&
    2021 ≤ x.dischargeYear && x.dischargeYear ≤ 2025 &&
    (x.privateEducationLoan || (x.expresslyPostsecondary && x.madeInsuredOrGuaranteedByGovernmentOr25AInstitution)) &&
    !(x.sectionCOrganizationOrPrivateEducationLenderMadeLoan && x.dischargedForServiceToThatOrganizationOrLender))
    (x.includibleDischargeCents)

def debtLaw (x : EducationDebt) : Outcome Nat → Prop :=
  effectLaw ((¬x.sectionCOrganizationOrPrivateEducationLenderMadeLoan ∨ ¬x.dischargedForServiceToThatOrganizationOrLender) ∧
    (x.expresslyPostsecondary ∧ x.madeInsuredOrGuaranteedByGovernmentOr25AInstitution ∨ x.privateEducationLoan) ∧
    2020 < x.dischargeYear ∧ x.dischargeYear < 2026 ∧ 2020 < x.taxableYearBegan ∧ x.taxableYearBegan < 2026)
    fun v => v = x.includibleDischargeCents

theorem debt_agrees (x : EducationDebt) (y : Outcome Nat) :
    debtRun x = y ↔ debtLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; exact eq_comm

def debt : Rule := rule debtLaw debtRun debt_agrees ⟨2025,2025,true,true,false,false,false,185000⟩


structure ElectronicNotice where
  boardRegulationInForce : Bool
  requestedByTaxpayerOrAuthorizedRepresentativeUnderRegulation : Bool
  part10ThisPartOr11AuthorizedCommunication : Bool
  taxpayerDesignatedMethod : Bool
  viewingInLimitedAccessSecureBoardFolder : Bool
  advisedOfConsequencesOfChoiceAndNonresponseBeforeConsent : Bool
  plainLanguageWarningOfRightsLost : Bool
  deriving Repr, ToJson, FromJson


def noticeWarningsRun (x : ElectronicNotice) : Outcome Bool :=
  ordinaryWhen (x.boardRegulationInForce && x.requestedByTaxpayerOrAuthorizedRepresentativeUnderRegulation &&
    x.part10ThisPartOr11AuthorizedCommunication && x.taxpayerDesignatedMethod &&
    x.viewingInLimitedAccessSecureBoardFolder)
    (x.advisedOfConsequencesOfChoiceAndNonresponseBeforeConsent && x.plainLanguageWarningOfRightsLost)

def noticeWarningsLaw (x : ElectronicNotice) : Outcome Bool → Prop :=
  effectLaw (x.viewingInLimitedAccessSecureBoardFolder ∧ x.taxpayerDesignatedMethod ∧
    x.part10ThisPartOr11AuthorizedCommunication ∧
    x.requestedByTaxpayerOrAuthorizedRepresentativeUnderRegulation ∧ x.boardRegulationInForce)
    fun v => v ↔ x.plainLanguageWarningOfRightsLost ∧ x.advisedOfConsequencesOfChoiceAndNonresponseBeforeConsent

theorem noticeWarnings_agrees (x : ElectronicNotice) (y : Outcome Bool) :
    noticeWarningsRun x = y ↔ noticeWarningsLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; rw [bool_equivalence]; simp; grind

def noticeWarnings : Rule := rule noticeWarningsLaw noticeWarningsRun noticeWarnings_agrees ⟨true,true,true,true,true,true,false⟩


structure CourtCollections where
  fiscalYearBegan : Nat
  articleCostsCents : Nat
  articleCollectionsCents : Nat
  deriving Repr, ToJson, FromJson


def costGoalRun (x : CourtCollections) : Outcome Bool :=
  ordinaryWhen (x.fiscalYearBegan ≥ 2025)
    (5*x.articleCostsCents ≤ x.articleCollectionsCents)

def costGoalLaw (x : CourtCollections) : Outcome Bool → Prop :=
  effectLaw (x.fiscalYearBegan > 2024)
    fun v => v ↔ 100*x.articleCostsCents ≤ 20*x.articleCollectionsCents

theorem costGoal_agrees (x : CourtCollections) (y : Outcome Bool) :
    costGoalRun x = y ↔ costGoalLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; rw [bool_equivalence]; simp; grind

def costGoal : Rule := rule costGoalLaw costGoalRun costGoal_agrees ⟨2025,20000,100000⟩


structure HopeData where
  solelyHopeEligibility : Bool
  identityProvidedByTreasurer : Bool
  sharingAgreementOrDataInterface : Bool
  taxpayerReportedFederalAgiInFtbRecord : Bool
  federalTaxInformation : Bool
  mostRecentOrPrecedingYearAvailable : Bool
  deriving Repr, ToJson, FromJson


def hopeDutyRun (x : HopeData) : Outcome Bool :=
  ordinaryWhen (x.solelyHopeEligibility)
    (x.identityProvidedByTreasurer && x.sharingAgreementOrDataInterface &&
      x.taxpayerReportedFederalAgiInFtbRecord && !x.federalTaxInformation &&
      x.mostRecentOrPrecedingYearAvailable)

def hopeDutyLaw (x : HopeData) : Outcome Bool → Prop :=
  effectLaw (x.solelyHopeEligibility)
    fun v => v ↔ ¬x.federalTaxInformation ∧ x.mostRecentOrPrecedingYearAvailable ∧
      x.taxpayerReportedFederalAgiInFtbRecord ∧ x.sharingAgreementOrDataInterface ∧ x.identityProvidedByTreasurer

theorem hopeDuty_agrees (x : HopeData) (y : Outcome Bool) :
    hopeDutyRun x = y ↔ hopeDutyLaw x y := by
  apply effect_agrees
  · rfl
  · intro v; rw [bool_equivalence]; simp; grind

def hopeDuty : Rule := rule hopeDutyLaw hopeDutyRun hopeDuty_agrees ⟨true,true,true,true,false,true⟩


structure Forfeiture where
  under30436e : Bool
  under30436b : Bool
  underBpcDivision8_6 : Bool
  cigarettes : Bool
  tobaccoOrFlavoredTobaccoOrFlavorEnhancer : Bool
  deriving Repr, ToJson, FromJson


def mustDestroyRun (x : Forfeiture) : Outcome Bool :=
  ordinaryWhen (true)
    (x.under30436e || (x.under30436b && x.cigarettes) ||
      (x.underBpcDivision8_6 && (x.cigarettes || x.tobaccoOrFlavoredTobaccoOrFlavorEnhancer)))

def mustDestroyLaw (x : Forfeiture) : Outcome Bool → Prop :=
  effectLaw (True)
    fun v => v ↔ (x.cigarettes ∧ (x.under30436b ∨ x.underBpcDivision8_6)) ∨
      x.under30436e ∨ (x.tobaccoOrFlavoredTobaccoOrFlavorEnhancer ∧ x.underBpcDivision8_6)

theorem mustDestroy_agrees (x : Forfeiture) (y : Outcome Bool) :
    mustDestroyRun x = y ↔ mustDestroyLaw x y := by
  apply effect_agrees
  · simp
  · intro v; rw [bool_equivalence]; simp; grind

def mustDestroy : Rule := rule mustDestroyLaw mustDestroyRun mustDestroy_agrees ⟨false,false,true,false,true⟩


structure AlcoholLevy where
  personallyFirstClassMailOrElectronicallyServed : Bool
  institution : Bool
  amountDueStatedAndProperOfficeServed : Bool
  noticeCents : Nat
  coveredValueHeldOnService : Nat
  paymentsDueAfterServiceBeforeExpiry : Nat
  deriving Repr, ToJson, FromJson


def withheldRun (x : AlcoholLevy) : Outcome Nat :=
  ordinaryWhen (x.personallyFirstClassMailOrElectronicallyServed &&
    (!x.institution || x.amountDueStatedAndProperOfficeServed))
    (min x.noticeCents (x.coveredValueHeldOnService + x.paymentsDueAfterServiceBeforeExpiry))

def withheldLaw (x : AlcoholLevy) : Outcome Nat → Prop :=
  effectLaw ((x.institution → x.amountDueStatedAndProperOfficeServed) ∧
    x.personallyFirstClassMailOrElectronicallyServed)
    fun v => v ≤ x.noticeCents ∧ v ≤ x.coveredValueHeldOnService + x.paymentsDueAfterServiceBeforeExpiry ∧
      (v = x.noticeCents ∨ v = x.coveredValueHeldOnService + x.paymentsDueAfterServiceBeforeExpiry)

theorem withheld_agrees (x : AlcoholLevy) (y : Outcome Nat) :
    withheldRun x = y ↔ withheldLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; omega

def withheld : Rule := rule withheldLaw withheldRun withheld_agrees ⟨true,false,false,2500,1100,1900⟩

end TaxLaw.CheckCalifornia.Recent
