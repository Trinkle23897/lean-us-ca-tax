import TaxLaw.SpecialReassessments
namespace TaxLaw.DamageLaw
open Lean
open Parcel
deriving instance Repr,FromJson,ToJson for Destroyed, Replacement
theorem repair_or_total (x : Destroyed) (v : Bool) :
 some (replacementAvailable x)=some v ↔
 (v ↔ x.governorDisaster ∧ x.yearLoss>1981 ∧ (x.costRepair>x.valueBefore ∨ x.insuranceTotalLoss)) := by
 simp [replacementAvailable,ExclusionLaw.sameAnswer v];grind
structure Mobile where
 damage : Destroyed
 swornDeclarationAndRequiredHCDInformationForwarded : Bool
 comparableSizeUtilityLocationFoundByAssessor : Bool
 administeringAgencyApproved : Bool
 subsequentOwner : Bool
 independentlyEntitled : Bool
 localTaxOriginal : Bool
 localTaxNew : Bool
 localAtOldTaxableValueCents : Nat
 sameLicenseClassificationAmountWithinOldMaximumCents : Nat
 previousYearTaxPaidOrFeesDueCents : Nat
 noReliefCents : Nat
 deriving Repr,FromJson,ToJson
def replacementFor (x : Mobile) : Replacement :=
 ⟨x.damage,
 x.swornDeclarationAndRequiredHCDInformationForwarded && x.comparableSizeUtilityLocationFoundByAssessor &&
 x.administeringAgencyApproved && (!x.subsequentOwner || x.independentlyEntitled),
 x.localTaxOriginal,x.localTaxNew,x.localAtOldTaxableValueCents,x.sameLicenseClassificationAmountWithinOldMaximumCents,
 x.previousYearTaxPaidOrFeesDueCents,x.noReliefCents⟩
structure NewLevy where
 eligible : Bool
 countyAssessorIfLocalElseHCD : Bool
 underChapterCents : Option Nat
 taxOrFeeCents : Nat
 deriving DecidableEq,Repr,ToJson
def mobileLevy (x : Mobile) : NewLevy :=
 let u:=replacementFor x
 let ok:=replacementAvailable x.damage && u.ownerComparableAndApprovedWithDocumentation
 ⟨ok,x.localTaxNew,if ok then some (ceiling u) else none,replacementLimit u⟩
-- Upon denial, the ordinary assessment remains under Part 13
-- for local tax and HSC §§18115,18115.5 for license fees.
theorem assess_under_lesser (x : Mobile) (v : NewLevy) :
 some (mobileLevy x)=some v ↔
 v.countyAssessorIfLocalElseHCD=x.localTaxNew ∧
 (v.eligible ↔ replacementAvailable x.damage ∧ (x.subsequentOwner → x.independentlyEntitled) ∧
   x.swornDeclarationAndRequiredHCDInformationForwarded ∧ x.comparableSizeUtilityLocationFoundByAssessor ∧
   x.administeringAgencyApproved) ∧
 v.underChapterCents=(if ¬v.eligible then none else
    if x.localTaxNew=x.localTaxOriginal then
       some (if x.localTaxNew then x.localAtOldTaxableValueCents else x.sameLicenseClassificationAmountWithinOldMaximumCents)
    else some x.previousYearTaxPaidOrFeesDueCents) ∧
 v.taxOrFeeCents=min x.noReliefCents (v.underChapterCents.getD x.noReliefCents) := by
 cases v
 simp [mobileLevy,ceiling,replacementLimit,replacementFor];grind
def manufactured (insurance : Bool) : Mobile :=
 ⟨⟨2025,true,225000,225000,insurance⟩,true,true,true,false,false,false,true,235000,59000,80000,220000⟩
end TaxLaw.DamageLaw
