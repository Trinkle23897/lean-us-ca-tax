import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive CivilRemedy where
  | collectDelinquency | recoverErroneousRefund | recoverErroneousCredit
  | administrativeDetermination | taxpayerRefundSuit | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure RevenueAction where
  account : Account
  filedInCourtOnBehalfOfCalifornia : Bool
  remedy : CivilRemedy
  attorneyGeneralConsentsToVenueChange : Bool
  prosecutorConsentsToVenueChange : Bool
  courtOrderedChange : Bool
  deriving Repr, ToJson, FromJson

inductive CourtProvision where
  | prosecutionAndProcedure | prosecutionOnly | procedureOnly
  | venueChange | sacramentoVenue | ftbCollection
  | attachment485010 | attachmentWithoutBondOrAffidavit | attachmentWithoutAffidavit
  deriving Repr, DecidableEq

inductive CourtEffect where
  /-- Procedure covers service of summons, pleadings, proof, trials and appeals. -/
  | attorneyGeneralMustProsecuteCivilProcedureApplies
  | attorneyGeneralOrFTBCounselMustProsecuteCivilProcedureApplies
  | attorneyGeneralMustProsecute | civilProcedureApplies
  | courtMayOrderVenueChange | noAuthorityUnderThisSectionToMoveTrial
  | trialInSacramento | trialInCourtOrderedVenue
  | attorneyGeneralOrFTBCounselSacramento | attorneyGeneralOrFTBCounselChangedVenue
  | mayAttachUnderCCPTitle6point5Chapter5Without485010Showing
  | mayAttachWithoutPriorBondOrAffidavit | mayAttachWithoutPriorAffidavit
  deriving Repr, DecidableEq, ToJson

def suitMatches (p : Account) (collection : Bool) (x : RevenueAction) :=
  x.account == p && x.filedInCourtOnBehalfOfCalifornia &&
    (if collection then x.remedy == .collectDelinquency else
      [CivilRemedy.recoverErroneousRefund,.recoverErroneousCredit].contains x.remedy)

def stateSuit (p : Account) (collection : Bool) (x : RevenueAction) : Prop :=
  x.filedInCourtOnBehalfOfCalifornia ∧ x.account = p ∧
  ((collection ∧ x.remedy = .collectDelinquency) ∨
    (¬collection ∧ (x.remedy = .recoverErroneousRefund ∨ x.remedy = .recoverErroneousCredit)))

theorem suit_matches (p : Account) (c : Bool) (x : RevenueAction) :
    suitMatches p c x = true ↔ stateSuit p c x := by
  cases c <;> simp [suitMatches,stateSuit] <;> grind

def trialRun (p : Account) (c : Bool) (clause : CourtProvision) (x : RevenueAction) : Outcome CourtEffect :=
  let here := suitMatches p c x
  let consent := if p == .income then x.prosecutorConsentsToVenueChange else x.attorneyGeneralConsentsToVenueChange
  match clause with
  | .venueChange => resolveCases here x.attorneyGeneralConsentsToVenueChange
      .noAuthorityUnderThisSectionToMoveTrial .courtMayOrderVenueChange
  | .sacramentoVenue => resolveCases here (consent && x.courtOrderedChange)
      .trialInSacramento .trialInCourtOrderedVenue
  | .ftbCollection => resolveCases here (x.prosecutorConsentsToVenueChange && x.courtOrderedChange)
      .attorneyGeneralOrFTBCounselSacramento .attorneyGeneralOrFTBCounselChangedVenue
  | .prosecutionAndProcedure => ordinaryWhen here (if p == .income then
      .attorneyGeneralOrFTBCounselMustProsecuteCivilProcedureApplies else .attorneyGeneralMustProsecuteCivilProcedureApplies)
  | .prosecutionOnly => ordinaryWhen here .attorneyGeneralMustProsecute
  | .procedureOnly => ordinaryWhen here .civilProcedureApplies
  | .attachment485010 => ordinaryWhen here .mayAttachUnderCCPTitle6point5Chapter5Without485010Showing
  | .attachmentWithoutBondOrAffidavit => ordinaryWhen here .mayAttachWithoutPriorBondOrAffidavit
  | .attachmentWithoutAffidavit => ordinaryWhen here .mayAttachWithoutPriorAffidavit

def trialLaw (p : Account) (c : Bool) (clause : CourtProvision) (x : RevenueAction) : Outcome CourtEffect → Prop :=
  let suit := stateSuit p c x
  match clause with
  | .venueChange => legalCases suit x.attorneyGeneralConsentsToVenueChange
      .noAuthorityUnderThisSectionToMoveTrial .courtMayOrderVenueChange
  | .sacramentoVenue => legalCases suit (x.courtOrderedChange ∧
      ((p = .income ∧ x.prosecutorConsentsToVenueChange) ∨ (p ≠ .income ∧ x.attorneyGeneralConsentsToVenueChange)))
      .trialInSacramento .trialInCourtOrderedVenue
  | .ftbCollection => legalCases suit (x.courtOrderedChange ∧ x.prosecutorConsentsToVenueChange)
      .attorneyGeneralOrFTBCounselSacramento .attorneyGeneralOrFTBCounselChangedVenue
  | .prosecutionAndProcedure => effectLaw suit fun a =>
      (p = .income ∧ a = .attorneyGeneralOrFTBCounselMustProsecuteCivilProcedureApplies) ∨
      (p ≠ .income ∧ a = .attorneyGeneralMustProsecuteCivilProcedureApplies)
  | .procedureOnly => effectLaw suit (· = .civilProcedureApplies)
  | .prosecutionOnly => effectLaw suit (· = .attorneyGeneralMustProsecute)
  | .attachment485010 => effectLaw suit (· = .mayAttachUnderCCPTitle6point5Chapter5Without485010Showing)
  | .attachmentWithoutAffidavit => effectLaw suit (· = .mayAttachWithoutPriorAffidavit)
  | .attachmentWithoutBondOrAffidavit => effectLaw suit (· = .mayAttachWithoutPriorBondOrAffidavit)

theorem trial_agrees (p : Account) (c : Bool) (r : CourtProvision) (x : RevenueAction) (y : Outcome CourtEffect) :
    trialRun p c r x = y ↔ trialLaw p c r x y := by
  cases r <;> simp only [trialRun,trialLaw]
  all_goals first
    | apply cases_agree (suit_matches p c x)
    | apply effect_agrees (suit_matches p c x)
  all_goals grind

def trial (p : Account) (c : Bool) (r : CourtProvision) : Rule :=
  rule (trialLaw p c r) (trialRun p c r) (trial_agrees p c r)
    ⟨p,true,if c then .collectDelinquency else .recoverErroneousCredit,true,true,false⟩

inductive FurnishedAt where
  | sellerPermitApplication | permitApplicationUnderAccountPart | licenseApplication | registrationNumberApplication
  | permitIssuance | licenseIssuance | registrationNumberIssuance | timberOwnerRegistration | laterOrNever
  deriving Repr, DecidableEq, ToJson, FromJson

structure FirmRecord where
  account : Account
  applicantIsPartnership : Bool
  writtenAgreement : Bool
  titleToAllBusinessAssetsInPartnershipNameRequired : Bool
  applicantFurnishedToAgencyAt : FurnishedAt
  deriving Repr, ToJson, FromJson

inductive FirmProtection where
  | agencyExemptFromCorporations16307cAndD | preserveCorporations16307cAndD
  deriving Repr, DecidableEq, ToJson

def partnershipRun (p : Account) (x : FirmRecord) : Outcome FirmProtection :=
  let d := x.applicantFurnishedToAgencyAt
  let timely := if p == .sales then d == .sellerPermitApplication
    else if p == .timber then d == .timberOwnerRegistration
    else d != .sellerPermitApplication && d != .laterOrNever && d != .timberOwnerRegistration
  resolveCases (x.applicantIsPartnership && x.account == p)
    (timely && x.writtenAgreement && x.titleToAllBusinessAssetsInPartnershipNameRequired)
    .agencyExemptFromCorporations16307cAndD .preserveCorporations16307cAndD

def partnershipLaw (p : Account) (x : FirmRecord) : Outcome FirmProtection → Prop :=
  let d := x.applicantFurnishedToAgencyAt
  let timing :=
    (p = .sales ∧ d = .sellerPermitApplication) ∨ (p = .timber ∧ d = .timberOwnerRegistration) ∨
    (p ≠ .sales ∧ p ≠ .timber ∧
      (d = .permitApplicationUnderAccountPart ∨ d = .licenseApplication ∨
       d = .registrationNumberApplication ∨ d = .permitIssuance ∨ d = .licenseIssuance ∨ d = .registrationNumberIssuance))
  legalCases (x.account = p ∧ x.applicantIsPartnership)
    (x.writtenAgreement ∧ x.titleToAllBusinessAssetsInPartnershipNameRequired ∧ timing)
    .agencyExemptFromCorporations16307cAndD .preserveCorporations16307cAndD

theorem partnership_agrees (p : Account) (x : FirmRecord) (y : Outcome FirmProtection) :
    partnershipRun p x = y ↔ partnershipLaw p x y := by
  apply cases_agree
  · simp; grind
  · cases x.applicantFurnishedToAgencyAt <;> simp <;> grind

def partnership (p : Account) : Rule :=
  rule (partnershipLaw p) (partnershipRun p) (partnership_agrees p)
    ⟨p,true,true,true,if p == .timber then .timberOwnerRegistration else
      if p == .sales then .sellerPermitApplication else .permitApplicationUnderAccountPart⟩

theorem venue_and_agreement_requirements :
    trialRun .income true .ftbCollection ⟨.income,true,.collectDelinquency,false,true,false⟩ =
      .ordinary .attorneyGeneralOrFTBCounselSacramento ∧
    trialRun .sales false .prosecutionAndProcedure ⟨.sales,true,.administrativeDetermination,false,false,false⟩ =
      .outside ∧
    partnershipRun .sales ⟨.sales,true,true,true,.permitIssuance⟩ = .ordinary .agencyExemptFromCorporations16307cAndD ∧
    partnershipRun .diesel ⟨.diesel,true,true,true,.permitIssuance⟩ = .special .preserveCorporations16307cAndD :=
  by decide +kernel

theorem seller_permit_not_diesel_application :
    partnershipRun .diesel ⟨.diesel,true,true,true,.sellerPermitApplication⟩ =
      .ordinary .agencyExemptFromCorporations16307cAndD := by decide +kernel

end TaxLaw.CheckCalifornia
