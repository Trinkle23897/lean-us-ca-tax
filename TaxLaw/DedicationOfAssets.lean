import TaxLaw.AdditionalEntityExemptions
namespace TaxLaw.EntityIncomeLaw
open Lean
/-- A destination specified in the articles on dissolution. The
  financial-assistance route names additional eligible organizations. -/
inductive Destination where
   | charityUS | charityCA | publicFinanceCA | civicUS | civicCA
   | federalGovernment | stateOrLocal (publicPurpose : Bool) | other
   deriving Lean.FromJson, Lean.ToJson, Repr, DecidableEq

structure Continuation where
   distribution : Destination
   articlesTrustForExemptPurposesApprovedByFTB : Bool
   byOperationOfLaw : Bool
   continuesOnDissolutionAndImpossibilityIncludingDefault : Bool
   deriving Lean.FromJson, Lean.ToJson, Repr

def namedGrantee (finance : Bool) : Destination → Bool
  | .charityUS | .charityCA | .federalGovernment => true
  | .publicFinanceCA | .civicUS | .civicCA => finance
  | .stateOrLocal purpose => purpose
  | .other => false

def dedicatedTo (finance : Bool) (x : Continuation) :=
   namedGrantee finance x.distribution || x.articlesTrustForExemptPurposesApprovedByFTB ||
     x.byOperationOfLaw || x.continuesOnDissolutionAndImpossibilityIncludingDefault

theorem irrevocable (f : Bool) (x : Continuation) :
    dedicatedTo f x ↔
    x.continuesOnDissolutionAndImpossibilityIncludingDefault ∨ x.byOperationOfLaw ∨
    x.articlesTrustForExemptPurposesApprovedByFTB ∨
    x.distribution∈[.charityUS,.charityCA,.federalGovernment,.stateOrLocal true] ∨
    (f ∧ x.distribution∈[.publicFinanceCA,.civicUS,.civicCA]) := by
    cases h : x.distribution <;> simp [dedicatedTo,h,namedGrantee] <;> grind

inductive Aim where
  | religion | charity | science | publicSafetyTesting | literature | education
  | amateurCompetitionNationalOrInternational | crueltyPreventionChildrenOrAnimals | other
  deriving Lean.FromJson, Lean.ToJson, Repr, DecidableEq

structure Philanthropy where
  corporationCommunityChestOrTrust : Bool
  organizedAndOperatedOnlyFor : List Aim
  anyPrivateInurement : Bool
  substantialLegislativeWork : Bool
  election23704_5Passes : Option Bool
  campaignForOrAgainst : Bool
  providesEquipmentOrFacilities : Bool
  primarilyConductsOrDevelopsNationalInternationalCompetition : Bool
  localOrRegionalMembersOnly : Bool
  assets : Continuation
  exemptDeterminationPredatedDedicationAmendment : Bool
  deriving Lean.FromJson, Lean.ToJson, Repr

def sportsAim := Aim.amateurCompetitionNationalOrInternational
def onlySports (x : Philanthropy) :=
  !x.organizedAndOperatedOnlyFor.isEmpty &&
    x.organizedAndOperatedOnlyFor.all (· == sportsAim) &&
    x.primarilyConductsOrDevelopsNationalInternationalCompetition

def nonprofitClaim (x : Philanthropy) : TaxExempt.Entity :=
   .charity (x.corporationCommunityChestOrTrust &&
             !x.organizedAndOperatedOnlyFor.isEmpty &&
             !x.organizedAndOperatedOnlyFor.contains .other && !x.anyPrivateInurement)
       (x.election23704_5Passes.getD (!x.substantialLegislativeWork))
       x.campaignForOrAgainst
       (x.providesEquipmentOrFacilities && x.organizedAndOperatedOnlyFor.contains sportsAim)
       (onlySports x) (dedicatedTo false x.assets)

structure PublicBenefit where
   charityCategory : Bool
   sportsWaiver : Bool
   localMembershipAloneProtected : Bool
   lackOfDedicationSoleRevocationBarred : Bool
   deriving Lean.ToJson, Repr, DecidableEq

def charitableStatus (x : Philanthropy) : PublicBenefit :=
   ⟨TaxExempt.satisfies true (nonprofitClaim x),onlySports x,
     onlySports x && x.localOrRegionalMembersOnly,
     x.exemptDeterminationPredatedDedicationAmendment⟩

def charitableTerms (x : Philanthropy) :=
   x.corporationCommunityChestOrTrust ∧ x.organizedAndOperatedOnlyFor ≠ [] ∧
   Aim.other ∉ x.organizedAndOperatedOnlyFor ∧ ¬x.anyPrivateInurement ∧
   x.election23704_5Passes.getD (!x.substantialLegislativeWork) ∧
   ¬x.campaignForOrAgainst ∧ dedicatedTo false x.assets

theorem charity_with_sports_waiver (x : Philanthropy) (v : PublicBenefit) :
    some (charitableStatus x)=some v ↔
    (v.charityCategory ↔ charitableTerms x ∧
          (sportsAim∈x.organizedAndOperatedOnlyFor → x.providesEquipmentOrFacilities → onlySports x)) ∧
    (v.sportsWaiver ↔ x.organizedAndOperatedOnlyFor ≠ [] ∧
          (∀ a∈x.organizedAndOperatedOnlyFor,a=sportsAim) ∧
            x.primarilyConductsOrDevelopsNationalInternationalCompetition) ∧
    (v.localMembershipAloneProtected ↔ v.sportsWaiver ∧ x.localOrRegionalMembersOnly) ∧
    v.lackOfDedicationSoleRevocationBarred=x.exemptDeterminationPredatedDedicationAmendment := by
   cases v
   have waiver : onlySports x ↔ x.organizedAndOperatedOnlyFor ≠ [] ∧
          (∀ a∈x.organizedAndOperatedOnlyFor,a=sportsAim) ∧
            x.primarilyConductsOrDevelopsNationalInternationalCompetition := by
       simp [onlySports,List.all_eq_true,and_assoc]
   rw [←waiver]
   simp [charitableTerms,charitableStatus,nonprofitClaim,TaxExempt.satisfies];grind

inductive PublicBody where
  | california | city | cityCounty | county | schools | educationBoard | publicCorporation
  | hospitalDistrict | otherSpecialDistrict | other
  deriving Lean.FromJson, Lean.ToJson, Repr, DecidableEq

structure Assistance where
  nonprofitPublicBenefitCorpPart2 : Bool
  primarySpecificPurposeRendersListedPropertyAid : Bool
  recipient : PublicBody
  financingLimitedToParticipationCertificatesOrSimilar : Bool
  assets : Continuation
  revokedForNoncompliance23701f : Bool
  deriving Lean.FromJson, Lean.ToJson, Repr

def financialStatus (x : Assistance) :=
   let body := x.nonprofitPublicBenefitCorpPart2 && x.primarySpecificPurposeRendersListedPropertyAid &&
       x.recipient != .other && x.financingLimitedToParticipationCertificatesOrSimilar
   (TaxExempt.satisfies true (.publicFinance body (dedicatedTo true x.assets)),
      x.revokedForNoncompliance23701f)

theorem public_finance_and_further_review (x : Assistance) (v : Bool × Bool) :
    some (financialStatus x)=some v ↔
     (v.1 ↔ x.nonprofitPublicBenefitCorpPart2 ∧ x.primarySpecificPurposeRendersListedPropertyAid ∧
        x.recipient ≠ .other ∧ x.financingLimitedToParticipationCertificatesOrSimilar ∧
        dedicatedTo true x.assets) ∧ v.2=x.revokedForNoncompliance23701f := by
   rcases v with ⟨a,b⟩
   simp [financialStatus,TaxExempt.satisfies];grind

def amateurCase (primary campaign : Bool) : Philanthropy :=
   ⟨true,[sportsAim],false,false,none,campaign,true,primary,true,
       ⟨.charityCA,false,false,false⟩,false⟩
end TaxLaw.EntityIncomeLaw
