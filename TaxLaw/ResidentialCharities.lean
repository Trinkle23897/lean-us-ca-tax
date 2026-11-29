import TaxLaw.CostOfExemptIncome
namespace TaxLaw.BondLaw
open Lean
structure Rehabilitation where
 adjustedBasisAtLaterOfStartOrHoldingPeriod : Nat
 expensesWithinSelectedPeriod : Nat
 monthsInSelectedPeriod : Nat
 extendedBySecretaryForCircumstancesOutsideControl : Bool
 beganWithinTwoYearsEndingOneYearAfterAcquisition : Bool
 deriving Repr,FromJson,ToJson
def substantial (x : Rehabilitation) :=
 x.beganWithinTwoYearsEndingOneYearAfterAcquisition &&
 x.expensesWithinSelectedPeriod > max 5000 x.adjustedBasisAtLaterOfStartOrHoldingPeriod &&
 (x.monthsInSelectedPeriod==24 || (x.monthsInSelectedPeriod>24 && x.extendedBySecretaryForCircumstancesOutsideControl))
theorem no_automatic_sixty_months (x : Rehabilitation) (v : Bool) :
 some (substantial x)=some v ↔ (v ↔
 x.beganWithinTwoYearsEndingOneYearAfterAcquisition ∧
 x.expensesWithinSelectedPeriod>5000 ∧ x.expensesWithinSelectedPeriod>x.adjustedBasisAtLaterOfStartOrHoldingPeriod ∧
 24≤x.monthsInSelectedPeriod ∧ (x.monthsInSelectedPeriod>24 → x.extendedBySecretaryForCircumstancesOutsideControl)) := by
 simp [substantial,ExclusionLaw.sameAnswer v];grind
structure FamilyRental where
 firstUseByThisIssue : Bool
 replacedInitialTaxableFinancingWithinReasonablePeriod : Bool
 replacementReasonablyExpectedInitially : Bool
 stateOrLocalProgramExistedAtFirstUse : Bool
 thisIsFirstExemptIssue : Bool
 qualifies142d : Bool
 rehab? : Option Rehabilitation
 deriving Repr,FromJson,ToJson
def firstUse (x : FamilyRental) :=
 x.firstUseByThisIssue ||
 (x.replacedInitialTaxableFinancingWithinReasonablePeriod && x.replacementReasonablyExpectedInitially) ||
 (!x.stateOrLocalProgramExistedAtFirstUse && x.thisIsFirstExemptIssue)
def exemptFamily (x : FamilyRental) :=
 x.qualifies142d || firstUse x || x.rehab?.any substantial
theorem three_rental_routes (x : FamilyRental) (v : Bool) :
 some (exemptFamily x)=some v ↔
 (v ↔ x.qualifies142d ∨ (∃ r, x.rehab?=some r ∧ substantial r) ∨ x.firstUseByThisIssue ∨
 (¬x.stateOrLocalProgramExistedAtFirstUse ∧ x.thisIsFirstExemptIssue) ∨
 (x.replacementReasonablyExpectedInitially ∧ x.replacedInitialTaxableFinancingWithinReasonablePeriod)) := by
 cases h:x.rehab? <;> simp [exemptFamily,firstUse,h,ExclusionLaw.sameAnswer v] <;> grind
structure Charity where
 issued : California.Date
 private141 : Bool
 net : Nat
 allGovernmentOr501c3 : Bool
 refiguredPrivateUseIncludingUnrelated : Nat
 refiguredPaymentsOrSecurity : Nat
 otherTestsStillPrivateAfter501c3Adjustment : Bool
 largestNonhospitalForCommonGroup : Nat
 hospital : Nat
 capitalAfterAugust5in1997 : Nat
 familyUnits : List FamilyRental
 electsOut : Bool
 alternateFacilityOrRedevelopmentUnder146 : Bool
 deriving Repr,FromJson,ToJson
def charityTest (x : Charity) : Issue.ExemptOrganization :=
 ⟨x.allGovernmentOr501c3,x.refiguredPrivateUseIncludingUnrelated,x.refiguredPaymentsOrSecurity,
  x.otherTestsStillPrivateAfter501c3Adjustment,x.largestNonhospitalForCommonGroup,x.hospital,
  if x.issued.stamp>19970805 then x.capitalAfterAugust5in1997 else 0,
  !(x.familyUnits.all exemptFamily),x.electsOut && x.alternateFacilityOrRedevelopmentUnder146⟩
def specialCharity (x : Charity) :=
 x.net>0 && x.private141 && Issue.charitable (charityTest x) x.net
def CharitableStatus (x : Charity) : Prop :=
 x.private141 ∧ x.net>0 ∧ x.allGovernmentOr501c3 ∧
 (20*x.refiguredPrivateUseIncludingUnrelated≤x.net ∨ 20*x.refiguredPaymentsOrSecurity≤x.net) ∧
 ¬x.otherTestsStillPrivateAfter501c3Adjustment ∧ (∀ a∈x.familyUnits, exemptFamily a) ∧
 (x.electsOut → ¬x.alternateFacilityOrRedevelopmentUnder146) ∧
 (x.largestNonhospitalForCommonGroup≤150000000 ∨ (x.hospital≤x.net ∧ 20*x.hospital≥19*x.net) ∨
    (x.issued.stamp>19970805 ∧ x.capitalAfterAugust5in1997≤x.net ∧ 20*x.capitalAfterAugust5in1997≥19*x.net))
theorem post_enactment_or_hospital (x : Charity) (v : Bool) :
 some (specialCharity x)=some v ↔ (v ↔ CharitableStatus x) := by
 simp [ExclusionLaw.sameAnswer v,specialCharity,Issue.charitable,charityTest,CharitableStatus,Issue.percentAtLeast];grind
def apartment (rehab : Nat) : FamilyRental :=
 ⟨false,true,false,true,true,false,some ⟨450000,rehab,24,false,true⟩⟩
def charityLoan (rehab : Nat) : Charity :=
 ⟨⟨2025,1,8⟩,true,10000000,true,500000,700000,false,20000000,0,0,[apartment rehab],false,false⟩
end TaxLaw.BondLaw
