import TaxLaw.LocalUtilities
namespace TaxLaw.FinancingLaw
open Lean
structure School where
 schoolBuildingRelatedSubordinateOr168Property : Bool
 publicElementaryOrSecondaryAtEnactment : Bool
 privateForProfitOwnerWithLocalOrStateEducationPact : Bool
 constructRehabRefurbishOrEquip : Bool
 transferAtEndForNothingFurther : Bool
 pactTerm : Nat
 issueTerm : Nat
 deriving Repr,ToJson,FromJson
def privateSchoolFacility (x : School) :=
 x.schoolBuildingRelatedSubordinateOr168Property && x.publicElementaryOrSecondaryAtEnactment &&
 x.privateForProfitOwnerWithLocalOrStateEducationPact && x.constructRehabRefurbishOrEquip &&
 x.transferAtEndForNothingFurther && x.pactTerm≤x.issueTerm
theorem temporary_private_ownership (x : School) (v : Bool) :
 some (privateSchoolFacility x)=some v ↔ (v ↔
 x.schoolBuildingRelatedSubordinateOr168Property ∧ x.publicElementaryOrSecondaryAtEnactment ∧
 x.privateForProfitOwnerWithLocalOrStateEducationPact ∧ x.constructRehabRefurbishOrEquip ∧
 x.transferAtEndForNothingFurther ∧ x.pactTerm≤x.issueTerm) := by
 simp [privateSchoolFacility,ExclusionLaw.sameAnswer v,and_assoc]
structure SchoolPool where
 population : Nat
 issueYear : Nat
 properlyElectedAndUnusedForSchoolsOnly : List (Nat × Nat)
 faceThisYearIncludingIssue : Nat
 deriving Repr,ToJson,FromJson
def schoolCarry (x : SchoolPool) :=
 ((x.properlyElectedAndUnusedForSchoolsOnly.filter fun t =>
     x.issueYear>t.1 && x.issueYear≤t.1+3).map Prod.snd).sum
def schoolLimit (x : SchoolPool) :=
 let total:=max (10*x.population) 5000000+schoolCarry x
 (total,decide (x.faceThisYearIncludingIssue≤total))
theorem school_specific_cap (x : SchoolPool) (v : Nat × Bool) :
 some (schoolLimit x)=some v ↔
 (if x.population<500000 then v.1=schoolCarry x+5000000 else v.1=schoolCarry x+10*x.population) ∧
 (v.2 ↔ x.faceThisYearIncludingIssue≤v.1) := by
 cases v; simp [schoolLimit]; grind

structure Refunding where
 matchingEarlierClassIncludingSeries : Bool
 earlierGreenBeforeOctober2012 : Bool
 averageMaturityNoLaterUsing147b2A : Bool
 amount : Nat
 refundedBalance : Nat
 daysFromIssueToRedemption : Nat
 redeemedUsingNetProceeds : Bool
 deriving Repr,ToJson,FromJson
def specialRefunding (green : Bool) (x : Refunding) :=
 x.matchingEarlierClassIncludingSeries && x.averageMaturityNoLaterUsing147b2A &&
 x.amount≤x.refundedBalance && x.daysFromIssueToRedemption≤90 &&
 (!green || (x.earlierGreenBeforeOctober2012 && x.redeemedUsingNetProceeds))
structure Infrastructure where
 greenInsteadOfHighway : Bool
 issueDate : Date
 refunding : Refunding
 authorityDesignatedToSingleProject : Nat
 cumulativeProjectFaceAmountIncludingThis : Nat
 cumulativeNationalAllocations : Nat
 deriving Repr,ToJson,FromJson
def nationalInvestment (x : Infrastructure) : Option Bool :=
 if !x.issueDate.valid then none else
 let normal:=x.cumulativeProjectFaceAmountIncludingThis≤x.authorityDesignatedToSingleProject
 let refund:=specialRefunding x.greenInsteadOfHighway x.refunding
 if x.greenInsteadOfHighway then
   some (normal && (refund || (x.issueDate.stamp≤20120930 && x.cumulativeNationalAllocations≤2000000000)))
 else some (refund || (normal && x.cumulativeNationalAllocations≤30000000000))
theorem two_refunding_exceptions (x : Infrastructure) (v : Bool) :
 nationalInvestment x=some v ↔ x.issueDate.valid ∧
 (v ↔ (x.greenInsteadOfHighway ∧ x.cumulativeProjectFaceAmountIncludingThis≤x.authorityDesignatedToSingleProject ∧
   (specialRefunding true x.refunding ∨ (x.issueDate.stamp≤20120930 ∧ x.cumulativeNationalAllocations≤2000000000))) ∨
 (¬x.greenInsteadOfHighway ∧ (specialRefunding false x.refunding ∨
 (x.cumulativeProjectFaceAmountIncludingThis≤x.authorityDesignatedToSingleProject ∧ x.cumulativeNationalAllocations≤30000000000)))) := by
 cases e:x.greenInsteadOfHighway <;> simp [nationalInvestment,e,ExclusionLaw.sameAnswer v] <;>grind
def replaceProject (green : Bool) : Infrastructure :=
 ⟨green,⟨2025,1,1⟩,⟨true,true,true,1000,1000,90,true⟩,1000,2000,31000000000⟩

structure Transport where
 surfaceOrQualifyingInternationalBridgeTunnel : Bool
 freightTruckRailOrRelatedTemporaryStore : Bool
 assistance23 : Bool
 assistance49 : Bool
 net : Nat
 spentWithinFiveYearsOrAuthorizedExtension : Nat
 allUnspentRedeemedWithin90DaysOfDeadline : Bool
 issuerRequestedAndShowedBeyondControl : Bool
 deriving Repr,ToJson,FromJson
def transportFunding (x : Transport) :=
 ((x.surfaceOrQualifyingInternationalBridgeTunnel && x.assistance23) ||
   (x.freightTruckRailOrRelatedTemporaryStore && (x.assistance23 || x.assistance49)),
 Issue.percentAtLeast 95 x.spentWithinFiveYearsOrAuthorizedExtension x.net ||
    x.allUnspentRedeemedWithin90DaysOfDeadline,x.issuerRequestedAndShowedBeyondControl)
theorem allowed_relief_for_unspent (x : Transport) (v : Bool × Bool × Bool) :
 some (transportFunding x)=some v ↔
 (v.1 ↔ ((x.freightTruckRailOrRelatedTemporaryStore ∨ x.surfaceOrQualifyingInternationalBridgeTunnel) ∧ x.assistance23) ∨
 (x.freightTruckRailOrRelatedTemporaryStore ∧ x.assistance49)) ∧
 (v.2.1 ↔ x.allUnspentRedeemedWithin90DaysOfDeadline ∨ (x.net>0 ∧
 x.spentWithinFiveYearsOrAuthorizedExtension≤x.net ∧ 20*x.spentWithinFiveYearsOrAuthorizedExtension≥19*x.net)) ∧
 v.2.2=x.issuerRequestedAndShowedBeyondControl := by
 rcases v with ⟨a,b,c⟩
 simp [transportFunding,Issue.percentAtLeast,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
end TaxLaw.FinancingLaw
