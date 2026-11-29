import TaxLaw.ConstructionPenalty
namespace TaxLaw.BondLaw
open Lean
-- These are statutory remedies, independent of any further
-- method authorized by regulation. All amounts in cents.
structure Failure where
 constructionPenalty : Bool
 noPrivateOtherThanCharity : Bool
 willfulNeglect : Bool
 delinquentAmount : Nat
 underpaymentInterest6621 : Nat
 partWaivedBySecretary : Nat
 originalNowPaid : Nat
 penaltyNowPaid : Nat
 secretaryTreatedAsTimely : Bool
 deriving Repr,FromJson,ToJson
def surcharge (x : Failure) :=
 (x.delinquentAmount+1)/2+x.underpaymentInterest6621-x.partWaivedBySecretary
def acceptable (x : Failure) :=
 (x.constructionPenalty || x.noPrivateOtherThanCharity) && !x.willfulNeglect &&
 x.originalNowPaid≥x.delinquentAmount && x.penaltyNowPaid≥surcharge x
def relief (x : Failure) :=
 (surcharge x,acceptable x,acceptable x && x.secretaryTreatedAsTimely,
  x.constructionPenalty && x.penaltyNowPaid<surcharge x)
theorem discretion_after_payment (x : Failure) (v : Nat × Bool × Bool × Bool) :
 some (relief x)=some v ↔
 v.1=surcharge x ∧
 (v.2.1 ↔ (x.constructionPenalty ∨ x.noPrivateOtherThanCharity) ∧ ¬x.willfulNeglect ∧
  x.originalNowPaid≥x.delinquentAmount ∧ x.penaltyNowPaid≥v.1) ∧
 (v.2.2.1 ↔ v.2.1 ∧ x.secretaryTreatedAsTimely) ∧
 (v.2.2.2 ↔ x.constructionPenalty ∧ v.1>x.penaltyNowPaid) := by
 rcases v with ⟨a,b,c,d⟩;simp [relief,acceptable,ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c,
    ExclusionLaw.sameAnswer d];grind
structure TaxingUnit where
 generalTaxingPowers : Bool
 subordinateOrOnBehalfOfTaxingUnit : Bool
 proportionalIrrevocableAllocationBeforeIssue : Nat
 otherIssuesBySubordinate : Nat
 anyPrivateActivity : Bool
 ownOrEntirelyIncludedLocalGovernmentUse : Nat
 net : Nat
 face : Nat
 expectedAggregatedIssuesIncludingAvoidanceAndSubordinate : Nat
 qualifyingCurrentRefundedPrincipal : Nat
 publicSchoolConstruction : Nat
 deriving Repr,FromJson,ToJson
def publicThreshold (x : TaxingUnit) := 5000000+min 10000000 x.publicSchoolConstruction
def publicRebate (x : TaxingUnit) :=
 let cap:=publicThreshold x
 !x.anyPrivateActivity && Issue.percentAtLeast 95 x.ownOrEntirelyIncludedLocalGovernmentUse x.net &&
 (x.generalTaxingPowers || (x.subordinateOrOnBehalfOfTaxingUnit && x.face≤cap &&
   x.face+x.otherIssuesBySubordinate≤x.proportionalIrrevocableAllocationBeforeIssue)) &&
 x.expectedAggregatedIssuesIncludingAvoidanceAndSubordinate-x.qualifyingCurrentRefundedPrincipal≤cap
theorem public_school_increase (x : TaxingUnit) (v : Bool) :
 some (publicRebate x)=some v ↔
 let m:=min 15000000 (5000000+x.publicSchoolConstruction)
 (v ↔ ¬x.anyPrivateActivity ∧ Issue.percentAtLeast 95 x.ownOrEntirelyIncludedLocalGovernmentUse x.net ∧
 x.expectedAggregatedIssuesIncludingAvoidanceAndSubordinate≤m+x.qualifyingCurrentRefundedPrincipal ∧
 (¬x.generalTaxingPowers → x.subordinateOrOnBehalfOfTaxingUnit ∧ x.face≤m ∧
   x.otherIssuesBySubordinate+x.face≤x.proportionalIrrevocableAllocationBeforeIssue)) := by
 have k:publicThreshold x=min 15000000 (5000000+x.publicSchoolConstruction):=by unfold publicThreshold;omega
 have arithmetic (a b : Nat) : a-b≤publicThreshold x ↔ a≤publicThreshold x+b:=by omega
 simp only [publicRebate,Option.some.injEq,←k,ExclusionLaw.sameAnswer v,Bool.and_eq_true,
   Bool.not_eq_true',Bool.or_eq_true,decide_eq_true_eq,arithmetic]
 grind
structure OldAgency where
 outside141a : Bool
 issuedByTaxingUnit : Bool
 excludedIndustrialOrPrivateLoanUnderPrior103 : Bool
 earlierAggregatedAfterAdjustments : Nat
 earlierThreshold : Nat
 deriving Repr,FromJson,ToJson
def legacyPublic (x : OldAgency) :=
 x.outside141a && x.issuedByTaxingUnit && !x.excludedIndustrialOrPrivateLoanUnderPrior103 &&
 x.earlierAggregatedAfterAdjustments≤x.earlierThreshold
structure RenewPublic where
 issue : TaxingUnit
 earlier : List (Bool × OldAgency)
 bothOriginalAndRefundedAverageAtMostThreeYears : Bool
 averageMaturityNoLater : Bool
 latestWithinThirtyOfOriginal : Bool
 deriving Repr,FromJson,ToJson
def rolledUnit (x : RenewPublic) :=
 !x.earlier.isEmpty && publicRebate x.issue && x.issue.face≤publicThreshold x.issue &&
 x.earlier.all (fun z=>z.1||legacyPublic z.2) && x.latestWithinThirtyOfOriginal &&
 (x.bothOriginalAndRefundedAverageAtMostThreeYears || x.averageMaturityNoLater)
theorem refund_portion_separately (x : RenewPublic) (v : Bool) :
 some (rolledUnit x)=some v ↔ (v ↔ publicRebate x.issue ∧
 x.issue.face≤publicThreshold x.issue ∧ x.earlier≠[] ∧
 (∀ a∈x.earlier, ¬a.1 → legacyPublic a.2) ∧ x.latestWithinThirtyOfOriginal ∧
 (¬x.bothOriginalAndRefundedAverageAtMostThreeYears → x.averageMaturityNoLater)) := by
 simp [rolledUnit,ExclusionLaw.sameAnswer v];grind
def schoolBudget (school : Nat) : TaxingUnit :=
 ⟨true,false,0,0,false,4000000,4000000,4050000,14000000,0,school⟩
end TaxLaw.BondLaw
