import TaxLaw.OperatorEquity
namespace TaxLaw.FinancingLaw
open Lean
-- California removes the federal §42(j) recapture provision.
-- Remedies come through the mandatory regulatory agreement.
structure Agreement where
 termYears : Nat
 committeeAndSponsorSubordinateWhereRequired : Bool
 recordedInProjectCounty : Bool
 identifiesStateAndLocalEnforcers : Bool
 beneficiaryRightsAndModified42Included : Bool
 irsNoticeAndRentSecurityClauses : Bool
 allDefaultRemediesIncluded : Bool
 deriving Repr,ToJson,FromJson
def filedAgreement (x : Agreement) :=
 x.termYears≥30 && x.committeeAndSponsorSubordinateWhereRequired &&
 x.recordedInProjectCounty && x.identifiesStateAndLocalEnforcers &&
 x.beneficiaryRightsAndModified42Included && x.irsNoticeAndRentSecurityClauses && x.allDefaultRemediesIncluded
theorem thirty_year_contract (x : Agreement) (v : Bool) :
 some (filedAgreement x)=some v ↔ (v ↔ x.termYears≥30 ∧
 x.committeeAndSponsorSubordinateWhereRequired ∧ x.recordedInProjectCounty ∧ x.identifiesStateAndLocalEnforcers ∧
 x.beneficiaryRightsAndModified42Included ∧ x.irsNoticeAndRentSecurityClauses ∧ x.allDefaultRemediesIncluded) := by
 simp [filedAgreement,ExclusionLaw.sameAnswer v,and_assoc]
structure Rights where
 agreement : Agreement
 tenantBeneficiaryOrIncomeQualifiedIndividual : Bool
 irsDeterminationFails42g : Bool
 defaultUnderAgreement : Bool
 uncuredAfterReasonablePeriod : Bool
 deriving Repr,ToJson,FromJson
structure Remedies where
 apply42j : Bool
 enforceInStateCourt : Bool
 sponsorMustNotifyCommitteeOrDesignee : Bool
 sponsorExpressRightToKeepRents : Bool
 rentCollectionPossessionSpecificPerformanceReceiverOrOtherRelief : Bool
 deriving DecidableEq,Repr,ToJson
def regulate (x : Rights) : Option Remedies :=
 if filedAgreement x.agreement then some ⟨false,x.tenantBeneficiaryOrIncomeQualifiedIndividual,
  x.irsDeterminationFails42g,!x.defaultUnderAgreement,x.defaultUnderAgreement && x.uncuredAfterReasonablePeriod⟩ else none
theorem remedies_replace_recapture (x : Rights) (v : Remedies) :
 regulate x=some v ↔ filedAgreement x.agreement ∧ ¬v.apply42j ∧
 v.enforceInStateCourt=x.tenantBeneficiaryOrIncomeQualifiedIndividual ∧
 v.sponsorMustNotifyCommitteeOrDesignee=x.irsDeterminationFails42g ∧
 (v.sponsorExpressRightToKeepRents ↔ ¬x.defaultUnderAgreement) ∧
 (v.rentCollectionPossessionSpecificPerformanceReceiverOrOtherRelief ↔
  x.defaultUnderAgreement ∧ x.uncuredAfterReasonablePeriod) := by cases v;simp [regulate];grind
def affectedOccupant (cure : Bool) : Rights :=
 ⟨⟨30,true,true,true,true,true,true⟩,true,true,true,!cure⟩

structure SponsorThreshold where
 regionalNeedAndDemand : Bool
 sufficientFinanceAndExtendedOperations : Bool
 enforceableCommitment : Nat
 totalEstimatedFinancing : Nat
 siteControlMaintained : Bool
 zoningCompliance : Bool
 teamExperienceAndCapacity : Bool
 feasibilityDemonstratedIncludingDevelopmentFeeLimit : Bool
 deriving Repr,ToJson,FromJson
def atApplication (x : SponsorThreshold) :=
 x.regionalNeedAndDemand && x.sufficientFinanceAndExtendedOperations && x.totalEstimatedFinancing>0 &&
 2*x.enforceableCommitment≥x.totalEstimatedFinancing && x.siteControlMaintained && x.zoningCompliance &&
 x.teamExperienceAndCapacity && x.feasibilityDemonstratedIncludingDevelopmentFeeLimit
theorem seven_filing_tests (x : SponsorThreshold) (v : Bool) :
 some (atApplication x)=some v ↔ (v ↔
 x.regionalNeedAndDemand ∧ x.sufficientFinanceAndExtendedOperations ∧ x.totalEstimatedFinancing>0 ∧
 x.enforceableCommitment≥(x.totalEstimatedFinancing+1)/2 ∧ x.siteControlMaintained ∧ x.zoningCompliance ∧
 x.teamExperienceAndCapacity ∧ x.feasibilityDemonstratedIncludingDevelopmentFeeLimit) := by
 simp [atApplication,ExclusionLaw.sameAnswer v];grind
structure Preference where
 atFiling : SponsorThreshold
 extraCreditG1B : Bool
 affordableToLowestIncomes : Bool
 longestCommitment : Bool
 substantialQualifiedUnitsWithThreeBedroomsForLargeFamilies : Bool
 singleRoomForVeryLow : Bool
 atRiskOfConversion : Bool
 costs : Nat
 publicLongTermSupport : Nat
 equity : Nat
 uncommonAmenities : Bool
 deriving Repr,ToJson,FromJson
def criteria (x : Preference) : List Bool :=
 [x.substantialQualifiedUnitsWithThreeBedroomsForLargeFamilies,x.singleRoomForVeryLow,x.atRiskOfConversion,
     20*x.publicLongTermSupport≥3*x.costs || 10*x.equity≥3*x.costs,x.uncommonAmenities]
def prioritize (x : Preference) : Option (Bool × List Bool) :=
 if x.costs=0 then none else
 if !atApplication x.atFiling || x.extraCreditG1B then some (false,[])
 else some (x.affordableToLowestIncomes && x.longestCommitment,criteria x)
theorem preference_at_filing (x : Preference) (v : Bool × List Bool) :
 prioritize x=some v ↔ x.costs>0 ∧
 if atApplication x.atFiling ∧ ¬x.extraCreditG1B then
    (v.1 ↔ x.affordableToLowestIncomes ∧ x.longestCommitment) ∧ v.2=criteria x
 else v=(false,[]) := by cases v;simp [prioritize];grind
def sitePreference : Preference :=
 ⟨⟨true,true,250000,500000,true,true,true,true⟩,false,true,true,false,false,true,100000,15000,0,true⟩
end TaxLaw.FinancingLaw
