import TaxLaw.ScholarshipFunding
namespace TaxLaw.BondLaw
open Lean
-- Issuance amounts in dollars. Identify all relevant subordinate
-- issuers, principals and beneficiaries BEFORE preparing the list.
structure SmallIssuerShare where
 thisIssuerOrAgent : Bool
 subordinateOrItsAgent : Bool
 statutoryAntiAvoidanceGrouping : Bool
 anticipated : Nat
 anyExemptNonCharityPrivateOrCoveredTransitionDebt : Bool
 currentRefundOnlyOutstanding : Nat
 multiplePublicBeneficiaries : Bool
 reasonableIrrevocableAgreementByAllBeforeIssue : Bool
 allocatedAfterExceptions : Nat
 deriving Repr,FromJson,ToJson
def included265 (x : SmallIssuerShare) :=
 x.thisIssuerOrAgent || x.subordinateOrItsAgent || x.statutoryAntiAvoidanceGrouping
def chargedShare (x : SmallIssuerShare) : Option Nat :=
 let net:=x.anticipated-x.currentRefundOnlyOutstanding
 if x.anyExemptNonCharityPrivateOrCoveredTransitionDebt then some 0
 else if x.multiplePublicBeneficiaries && x.reasonableIrrevocableAgreementByAllBeforeIssue then
   if x.allocatedAfterExceptions≤net then some x.allocatedAfterExceptions else none
 else some (if included265 x then net else 0)
theorem count_beneficiary (x : SmallIssuerShare) (v : Nat) :
 chargedShare x=some v ↔
 if x.anyExemptNonCharityPrivateOrCoveredTransitionDebt then v=0
 else if x.multiplePublicBeneficiaries ∧ x.reasonableIrrevocableAgreementByAllBeforeIssue
 then v=x.allocatedAfterExceptions ∧ v≤x.anticipated-x.currentRefundOnlyOutstanding
 else if x.thisIssuerOrAgent ∨ x.subordinateOrItsAgent ∨ x.statutoryAntiAvoidanceGrouping
 then v+min x.anticipated x.currentRefundOnlyOutstanding=x.anticipated
 else v=0 := by simp [chargedShare,included265];grind
def reliefYears (year : Nat) := year==2009 || year==2010
def issuer265 (x : Nat × String × Option String) :=
 (if reliefYears x.1 then 30000000 else 10000000,
  if reliefYears x.1 then x.2.2.getD x.2.1 else x.2.1)
theorem charitable_beneficiary (x : Nat × String × Option String) (v : Nat × String) :
 some (issuer265 x)=some v ↔
 if 2009≤x.1 ∧ x.1≤2010 then v=(30000000,x.2.2.getD x.2.1) else v=(10000000,x.2.1) := by
 simp [issuer265,reliefYears];grind
structure Renewed where
 originalQualifiedIncludingChain : Bool
 currentRefundOnlyAndFullyCoveredByOutstanding : Bool
 averageNotLaterWeightedByIssuePrice : Bool
 originalAndRefundedAverageAtMostThreeYears : Bool
 dueWithinThirtyYearsOfOriginal : Bool
 deriving Repr,FromJson,ToJson
def continuation (x : Renewed) :=
 x.originalQualifiedIncludingChain && x.currentRefundOnlyAndFullyCoveredByOutstanding &&
 (x.averageNotLaterWeightedByIssuePrice || x.originalAndRefundedAverageAtMostThreeYears) &&
 x.dueWithinThirtyYearsOfOriginal
structure Designation where
 issued : California.Date
 whollyExempt : Bool
 privateActivity : Bool
 charityOrRefundOfPre19860808NonDevelopmentNonPrivateLoan : Bool
 designated : Bool
 anticipatedExemptAfterGroupAndShares : Nat
 annualDesignatedIncludingCurrentExcludingAutomatic : Nat
 anyRefundInIssue : Bool
 aggregateFaceOfIssue : Nat
 refund : Option Renewed
 deriving Repr,FromJson,ToJson
def ceiling265 (x : Designation) := (issuer265 (x.issued.year,"",none)).1
def automatic (x : Designation) := x.anyRefundInIssue && x.refund.any continuation
def designable (x : Designation) :=
 x.designated && (!x.privateActivity || x.charityOrRefundOfPre19860808NonDevelopmentNonPrivateLoan) &&
 x.anticipatedExemptAfterGroupAndShares≤ceiling265 x && x.annualDesignatedIncludingCurrentExcludingAutomatic≤ceiling265 x
def bankEligible (x : Designation) :=
 x.issued.valid && x.issued.stamp>19860807 && x.whollyExempt &&
 (!x.anyRefundInIssue || x.aggregateFaceOfIssue≤ceiling265 x) &&
 (automatic x || designable x)
theorem refund_size_still_binds (x : Designation) (v : Bool) :
 some (bankEligible x)=some v ↔
 (v ↔ x.issued.valid ∧ x.issued.stamp≥19860808 ∧ x.whollyExempt ∧
 (x.anyRefundInIssue→x.aggregateFaceOfIssue≤ceiling265 x) ∧
 (automatic x ∨ (x.designated ∧ (x.privateActivity→x.charityOrRefundOfPre19860808NonDevelopmentNonPrivateLoan) ∧
 max x.anticipatedExemptAfterGroupAndShares x.annualDesignatedIncludingCurrentExcludingAutomatic≤ceiling265 x))) := by
 simp [bankEligible,designable,ExclusionLaw.sameAnswer v];grind
theorem deemed_without_designation (x : Renewed) (v : Bool) :
 some (continuation x)=some v ↔
 (v ↔ x.originalQualifiedIncludingChain ∧ x.dueWithinThirtyYearsOfOriginal ∧
 x.currentRefundOnlyAndFullyCoveredByOutstanding ∧
 (¬x.originalAndRefundedAverageAtMostThreeYears → x.averageNotLaterWeightedByIssuePrice)) := by
 simp [continuation,ExclusionLaw.sameAnswer v];grind
def creditUnionIssue (face : Nat) : Designation :=
 ⟨⟨2025,6,6⟩,true,false,false,false,40000000,3000000,true,face,some ⟨true,true,false,true,true⟩⟩
end TaxLaw.BondLaw
