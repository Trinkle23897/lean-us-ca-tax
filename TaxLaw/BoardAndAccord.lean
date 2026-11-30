import TaxLaw.InterstateBoard
import TaxLaw.LocalCaseProof
namespace TaxLaw.RetailTransactionsLaw
open Lean
deriving instance Repr,ToJson,FromJson for Shops.Agreement
open Shops (Agreement)

def actName (market : Bool) (_ : Unit) :=
   if market then "Marketplace Facilitator Act" else "Streamlined Sales Tax Project"

theorem statutory_name (m : Bool) (u : Unit) (v : String) :
   some (actName m u) = some v ↔
      (m ∧ v="Marketplace Facilitator Act") ∨ (¬m ∧ v="Streamlined Sales Tax Project") := by
   cases m <;> simp [actName,eq_comm]

structure Certification where
   usStateOrDC : Bool
   hasEnteredAgreement : Bool
   jointCertificationBySignatories : Bool
   softwareComputesTaxByJurisdiction : Bool
   computesRemittance : Bool
   keepsRecord : Bool
   agentPerformsAllSellerFunctions : Bool
   deriving Repr,ToJson,FromJson

def certified (x : Certification) :=
   (x.usStateOrDC && x.hasEnteredAgreement,
    x.jointCertificationBySignatories && x.softwareComputesTaxByJurisdiction &&
      x.computesRemittance && x.keepsRecord,
    x.jointCertificationBySignatories && x.agentPerformsAllSellerFunctions)

theorem signatory_and_services (x : Certification) (v : Bool × Bool × Bool) :
   some (certified x)=some v ↔
     (v.1 ↔ x.usStateOrDC ∧ x.hasEnteredAgreement) ∧
     (v.2.1 ↔ x.jointCertificationBySignatories ∧ x.softwareComputesTaxByJurisdiction ∧
         x.computesRemittance ∧ x.keepsRecord) ∧
     (v.2.2 ↔ x.jointCertificationBySignatories ∧ x.agentPerformsAllSellerFunctions) := by
   rcases v with ⟨_,_,_⟩; simp [certified]; grind

inductive Delegate where
   | rulesMajoritySenator | rulesMinoritySenator
   | speakerMajorityAssembly | speakerMinorityAssembly
   | equalization | franchiseTax | finance
   deriving Repr,ToJson,DecidableEq

def boardMembers : List Delegate :=
   [.rulesMajoritySenator,.rulesMinoritySenator,.speakerMajorityAssembly,
    .speakerMinorityAssembly,.equalization,.franchiseTax,.finance]

structure Representation where
   composition : List Delegate
   mayAttendMeeting : Bool
   representsAndVotesOnAdoptionOrAmendment : Bool
   quarterlyReportAndRecommendationsToBothRevenueAndTaxCommittees : Bool
   deriving Repr,ToJson,DecidableEq

def represent (onlyAuthorizedStates : Bool) : Representation :=
   ⟨boardMembers,onlyAuthorizedStates,true,true⟩

theorem seven_delegates (onlyAuthorizedStates : Bool) (v : Representation) :
   some (represent onlyAuthorizedStates)=some v ↔
     v.composition=boardMembers ∧ v.composition.length=7 ∧ v.composition.Nodup ∧
     v.mayAttendMeeting=onlyAuthorizedStates ∧ v.representsAndVotesOnAdoptionOrAmendment ∧
     v.quarterlyReportAndRecommendationsToBothRevenueAndTaxCommittees := by
   have names : boardMembers.length=7 ∧ boardMembers.Nodup := by decide +kernel
   cases v; simp [represent]; grind

theorem conditions_to_sign (x : Agreement) (v : Bool) :
   some (Shops.permission x)=some v ↔
     (v ↔ x.stateRatesRestricted ∧ x.uniformSourcingExemptionsRemittanceReturns ∧
       x.centralRegistration ∧ x.noNexusFromRegistrationAndCollectionAlone ∧
       x.uniformBasesStateAdminLimitsDatesNoticesForLocal ∧ x.allowancesAndJointCostStudyPermitted ∧
       x.priorAndContinuingCompliance ∧ x.privacyAndConfidentiality ∧ x.privateAndNonmemberAdvisoryCouncils) := by
    simp [Shops.permission]; grind

/-- The two facts are membership as a sovereign and separate legislative
    implementation. Private claims here rely solely on the agreement. -/
structure Consequences where
   accordForJointAdministrationUnderEachStatesLaw : Bool
   memberBoundAndBenefited : Bool
   joiningItselfAmendsLaw : Bool
   separateEnactmentRequirementMet : Bool
   privateBenefitDirectlyByAgreement : Bool
   privateActionDefenseOrChallengeByConflict : Bool
   conflictInvalidatesLawOrApplication : Bool
   deriving Repr,ToJson,DecidableEq

def legalForce (x : Bool × Bool) : Consequences := ⟨true,x.1,false,x.2,false,false,false⟩

theorem accord_and_state_law (x : Bool × Bool) (v : Consequences) :
   some (legalForce x)=some v ↔
      v.accordForJointAdministrationUnderEachStatesLaw ∧ v.memberBoundAndBenefited=x.1 ∧
      ¬v.joiningItselfAmendsLaw ∧ v.separateEnactmentRequirementMet=x.2 ∧
      ¬v.privateBenefitDirectlyByAgreement ∧ ¬v.privateActionDefenseOrChallengeByConflict ∧
      ¬v.conflictInvalidatesLawOrApplication := by
    cases v; simp [legalForce]; grind

def agreement (privacy : Bool) : Agreement := ⟨true,true,true,true,true,true,true,privacy,true⟩
end TaxLaw.RetailTransactionsLaw
