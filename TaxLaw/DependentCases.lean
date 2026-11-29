import TaxLaw.StudentMonths
namespace TaxLaw.OrdinaryBase
open Lean
open Lists
inductive Authority where | literal | pub501
  deriving DecidableEq, Repr, ToJson, FromJson
inductive Joint152 where | noJoint | onlyWithholdingOrEstimatedRefund | otherJoint
  deriving DecidableEq, Repr, ToJson, FromJson
structure ClaimContext where
  filerOrJointSpouseClaimableInSameBeginningCalendarYear : Bool
  allSuchOthersFileOnlyForWithholdingOrEstimatedRefund : Bool
  subjectReturnSameCalendarYear : Joint152
  citizenNationalOrResidentUSCanadaMexico : Bool
  filerCitizenOrNational : Bool
  deriving Repr,ToJson,FromJson
def adoptionException (b : ClaimContext) (l : Link) (s : SharedHome) :=
  adopted152 l && lawfulMember s && b.filerCitizenOrNational
def sharedExceptions (agency : Authority) (b : ClaimContext) (l : Link) (s : SharedHome) :=
  (!b.filerOrJointSpouseClaimableInSameBeginningCalendarYear ||
    (agency == .pub501 && b.allSuchOthersFileOnlyForWithholdingOrEstimatedRefund)) &&
  (b.subjectReturnSameCalendarYear == .noJoint ||
    (agency == .pub501 && b.subjectReturnSameCalendarYear == .onlyWithholdingOrEstimatedRefund)) &&
  (b.citizenNationalOrResidentUSCanadaMexico || adoptionException b l s)
def claimed152 (agency : Authority) (b : ClaimContext) (l : Link) (s : SharedHome)
    (child relative : Bool) := sharedExceptions agency b l s && (child || relative)

theorem same_household (b : ClaimContext) (l : Link) (s : SharedHome) (a : adopted152 l) :
    Lists.read (.logic .allOf) [8,9]
      (evidenceFor [(8,lawfulMember s),(9,b.filerCitizenOrNational)]) =
      .resolved (.test (.condition (adoptionException b l s))) := by
  evaluate_group
  simp [adoptionException,a]
theorem dependent_classes (mode : Authority) (b : ClaimContext) (l : Link) (s : SharedHome)
    (c r : Bool) (ok : sharedExceptions mode b l s) :
    Lists.read (.logic .anyOf) [1,2] (evidenceFor [(1,c),(2,r)]) =
      .resolved (.test (.condition (claimed152 mode b l s c r))) := by
  evaluate_group; simp [claimed152,ok]
theorem cross_border_adoption (mode : Authority) (b : ClaimContext) (l : Link) (s : SharedHome)
    (non : b.citizenNationalOrResidentUSCanadaMexico = false)
    (yes : sharedExceptions mode b l s) :
    (l = .childLine .adopted 0 ∨ l = .childLine .placedForAdoption 0) ∧
    b.filerCitizenOrNational ∧ s.commonAbodeAndMemberAllYear ∧ s.violatesLocalLaw = false := by
  simp [sharedExceptions,non,adoptionException,adopted152,lawfulMember] at yes; grind

-- Section 152(c)(1) before applying the competing-claim rule.
def basicChild (l : Link) (home age : Bool) (self total : Nat) (joint : Joint152) :=
  linkQC l && home && age && 2*self ≤ total && joint != .otherJoint

theorem child_tests (l : Link) (home age : Bool) (self total : Nat) (joint : Joint152) :
    Lists.read (.logic .allOf) [12,13,14,15,16] (evidenceFor
      [(12,linkQC l),(13,home),(14,age),(15,2*self ≤ total),(16,joint != .otherJoint)]) =
      .resolved (.test (.condition (basicChild l home age self total joint))) := by
  evaluate_group; simp [basicChild,Bool.and_assoc]

theorem refund_only (b : ClaimContext) (l : Link) (s : SharedHome) (parent : linkQC l)
    (rule : b.subjectReturnSameCalendarYear = .onlyWithholdingOrEstimatedRefund)
    (f : b.filerOrJointSpouseClaimableInSameBeginningCalendarYear = false)
    (us : b.citizenNationalOrResidentUSCanadaMexico) :
    basicChild l true true 50 100 b.subjectReturnSameCalendarYear ∧
    claimed152 .pub501 b l s true false ∧
    !claimed152 .literal b l s true false := by
  simp [basicChild,parent,claimed152,sharedExceptions,rule,f,us]

-- Only §152(c)(4)(A) here. Parent-vs-parent and no eligible
-- parent claiming are different paths, handled by Kin.priority.
theorem parent_first (claimingParent onlyNonparents highest : Bool) :
    Lists.read (.logic .anyOf) [25,26]
      (evidenceFor [(25,claimingParent),(26,onlyNonparents && highest)]) =
      .resolved (.test (.condition (claimingParent || (onlyNonparents && highest)))) := by
  evaluate_group
theorem no_parent_election (a b : Int) :
    Kin.priority false a (.eligibleParentsDecline b) = some true ↔ b < a := by
  simp [Kin.priority]
end TaxLaw.OrdinaryBase
