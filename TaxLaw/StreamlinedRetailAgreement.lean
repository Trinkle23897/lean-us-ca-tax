import TaxLaw.StateRetailTaxLayers
import TaxLaw.FacilitatorReliefLimits

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw RetailTransactionsLaw

structure AgreementParty where
  certification : Certification
  individualOrLegalEntity : Bool
  buysGoodsOrReceivesService : Bool
  sellsLeasesOrRentsProperty : Bool
  offersServices : Bool
  separateStateEnactment : Bool
  deriving Repr, ToJson, FromJson

def interstatePartyRows (src : String) (p : AgreementParty) : Plan RegionalEffect :=
  let (state,software,provider) := certified p.certification
  let row := regionalRow
  if src == "6026" then
    ⟨src,[row true "Scope of this act.",row true "Streamlined Sales and Use Tax Agreement.",
      row true "Board of Governance or its designee.",row software "Certified automated system.",
      row provider "Certified service provider.",row p.individualOrLegalEntity "Person.",
      row true "Sales tax under Chapter 2, §6051 et seq.",
      row (p.individualOrLegalEntity && p.buysGoodsOrReceivesService) "Purchaser.",
      row (p.individualOrLegalEntity && p.sellsLeasesOrRentsProperty) "Seller." ++
        seek (p.offersServices && !p.sellsLeasesOrRentsProperty) "Check meaning of 'personal property of services'.",
      row true "Source by tax situs.",row p.certification.usStateOrDC "State.",row state "Signatory state.",
      row true "Use tax under Chapter 3, §6201 et seq."]⟩
  else
    let a := legalForce (state,p.separateStateEnactment)
    ⟨src,[row a.memberBoundAndBenefited "Bound and intended beneficiary." ++
        row (!state) "Any private benefit arises under member state law.",
      row (!a.privateActionDefenseOrChallengeByConflict)
        "Agreement or participation supplies no private cause, defense or inconsistency challenge to public action or inaction.",
      row (!a.conflictInvalidatesLawOrApplication) "Conflict cannot invalidate state law or its application."]⟩

structure GovernanceSeats where
  rulesMajoritySenators : Nat
  rulesMinoritySenators : Nat
  speakerMajorityAssembly : Nat
  speakerMinorityAssembly : Nat
  equalizationMembers : Nat
  franchiseBoardMembers : Nat
  financeMembers : Nat
  meetingOfAuthorizedStatesOnly : Bool
  deriving Repr, ToJson, FromJson
def governanceRows (src : String) (p : GovernanceSeats) : Plan RegionalEffect :=
  let g := represent p.meetingOfAuthorizedStatesOnly
  let filled := fun (d : Delegate) => match d with
    | .rulesMajoritySenator => p.rulesMajoritySenators
    | .rulesMinoritySenator => p.rulesMinoritySenators
    | .speakerMajorityAssembly => p.speakerMajorityAssembly
    | .speakerMinorityAssembly => p.speakerMinorityAssembly
    | .equalization => p.equalizationMembers
    | .franchiseTax => p.franchiseBoardMembers
    | .finance => p.financeMembers
  let roster := g.composition.all (fun d => filled d == 1)
  let row := regionalRow
  ⟨src,[row roster "Board filled. Rules and Speaker each choose both party delegates. BOE, FTB and Finance each have a seat." ++
      seek (!roster) "Check seven statutory seats and appointing authorities.",
    row g.mayAttendMeeting "May represent California at meeting of statutorily authorized states." ++
      row g.representsAndVotesOnAdoptionOrAmendment "Represent and vote California's position on adoption and amendments.",
    row g.quarterlyReportAndRecommendationsToBothRevenueAndTaxCommittees
      "Report negotiation progress quarterly and recommend statutory changes to Assembly and Senate Revenue and Taxation Committees."]⟩

structure RequiredAgreementTerms where
  stateRateLimits : Bool
  uniformSourcing : Bool
  uniformExemptSales : Bool
  uniformReturnsAndRemittance : Bool
  centralRegistration : Bool
  registrationAndCollectionAloneInconclusive : Bool
  restrictLocalBaseDifferences : Bool
  stateAdministrationNoLocalFilingPaymentRegistrationAudit : Bool
  restrictLocalRateChangesAndDateBoundaryChanges : Bool
  rateAndBoundaryNotices : Bool
  allowancesSpecified : Bool
  publicPrivateCostStudyAllowed : Bool
  certifyThenMaintainCompliance : Bool
  uniformPrivacyAndConfidentiality : Bool
  privateSectorCouncil : Bool
  nonmemberCouncil : Bool
  deriving Repr, ToJson, FromJson

def agreementTerms (p : RequiredAgreementTerms) : Shops.Agreement :=
  ⟨p.stateRateLimits,p.uniformSourcing && p.uniformExemptSales && p.uniformReturnsAndRemittance,
    p.centralRegistration,p.registrationAndCollectionAloneInconclusive,
    p.restrictLocalBaseDifferences && p.stateAdministrationNoLocalFilingPaymentRegistrationAudit &&
      p.restrictLocalRateChangesAndDateBoundaryChanges && p.rateAndBoundaryNotices,
    p.allowancesSpecified && p.publicPrivateCostStudyAllowed,p.certifyThenMaintainCompliance,
    p.uniformPrivacyAndConfidentiality,p.privateSectorCouncil && p.nonmemberCouncil⟩
def interstateTermsRows (src : String) (p : RequiredAgreementTerms) : Plan RegionalEffect :=
  let a := agreementTerms p
  let required := fun b => regionalRow b "Required of every member." ++ regionalRow (!b) "Required term missing."
  ⟨src,[regionalRow (Shops.permission a) "Agreement meets conditions to enter." ++
      regionalRow (!Shops.permission a) "Board may not enter agreement.",
    required a.stateRatesRestricted,required a.uniformSourcingExemptionsRemittanceReturns,
    required p.uniformSourcing,required p.uniformExemptSales,required p.uniformReturnsAndRemittance,
    required a.centralRegistration,required a.noNexusFromRegistrationAndCollectionAlone,
    required a.uniformBasesStateAdminLimitsDatesNoticesForLocal,required p.restrictLocalBaseDifferences,
    required p.stateAdministrationNoLocalFilingPaymentRegistrationAudit,required p.restrictLocalRateChangesAndDateBoundaryChanges,
    required p.rateAndBoundaryNotices,required a.allowancesAndJointCostStudyPermitted,
    required a.priorAndContinuingCompliance,required a.privacyAndConfidentiality,required a.privateAndNonmemberAdvisoryCouncils]⟩
def signedAgreement : RequiredAgreementTerms :=
  ⟨true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true⟩
def signatorySoftware : AgreementParty := ⟨⟨true,true,true,true,true,true,false⟩,false,false,false,false,true⟩
theorem notice_required_to_enter (p : RequiredAgreementTerms) (h : p.rateAndBoundaryNotices = false) :
    Shops.permission (agreementTerms p) = false := by simp [Shops.permission, agreementTerms, h]

end TaxLaw.StateProcedureLaw
