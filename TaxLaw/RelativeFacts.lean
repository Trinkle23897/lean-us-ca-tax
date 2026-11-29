import TaxLaw.DifferentClaims
namespace TaxLaw.ParentLaw
open Lean
open PersonalCredit OrdinaryBase

inductive WorkshopOperator where
  | charity501c3 (exempt501a : Bool)
  | stateOrPossessionOrSubdivision | unitedStatesOrDC | other
  deriving DecidableEq,ToJson,FromJson,Repr
structure WorkshopPay where
  disability : Disability
  disabilityTrainingAtSchool : Bool
  manager : WorkshopOperator
  medicalPurposePrincipal : Bool
  solelyFromIncidentalActivity : Bool
  amountAtWorkshop : Nat
  otherGross : Nat
  deriving ToJson,FromJson,Repr
def approvedOperator : WorkshopOperator → Bool
  | .charity501c3 exempt => exempt
  | .other => false
  | _ => true
def disregard (x : WorkshopPay) :=
  permanent22 x.disability && x.disabilityTrainingAtSchool && approvedOperator x.manager &&
    x.medicalPurposePrincipal && x.solelyFromIncidentalActivity
def sheltered (x : WorkshopPay) :=
  x.disability.duringRelevantYear ∧ x.disability.medicalImpairmentPreventsSubstantialGainfulActivity ∧
  (x.disability.expectedDeath ∨ 12 ≤ x.disability.actualOrExpectedContinuousMonths) ∧
  x.disability.proofAsRequired ∧ x.disabilityTrainingAtSchool ∧
  (x.manager = .charity501c3 true ∨ x.manager = .stateOrPossessionOrSubdivision ∨ x.manager = .unitedStatesOrDC) ∧
  x.medicalPurposePrincipal ∧ x.solelyFromIncidentalActivity
def testIncome (x : WorkshopPay) := x.otherGross + if disregard x then 0 else x.amountAtWorkshop
theorem workshop_conditions (x : WorkshopPay) (n : Nat) :
  some (testIncome x) = some n ↔
    (sheltered x ∧ n = x.otherGross) ∨ (¬sheltered x ∧ n = x.otherGross+x.amountAtWorkshop) := by
  have p : disregard x ↔ sheltered x := by
    cases m : x.manager <;> simp [disregard,sheltered,approvedOperator,m,permanent22,and_assoc]
  simp [testIncome,p];grind
def testAgreement (s : Shares) := if fullSupport s then some (multiple s) else none
def SecuredByGroup (x : Shares) : Prop :=
  10*x.mine > x.total ∧ 2*x.mine ≤ x.total ∧ x.total < 2*groupTotal x ∧
   ∀ c ∈ x.others, 2*c.support ≤ x.total ∧ (c.couldOtherwiseClaim → 10*c.support > x.total → c.writtenWaiver)
theorem group_support (x : Shares) (b : Bool) :
  testAgreement x = some b ↔ fullSupport x ∧ (b = true ↔ SecuredByGroup x) := by
  have t : multiple x = true ↔ fullSupport x ∧ SecuredByGroup x := by
   simp only [multiple,SecuredByGroup,Bool.and_eq_true,List.all_eq_true,otherSafe,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_true_eq]
   grind
  unfold testAgreement
  split <;> simp_all <;> grind
structure StudentGrant where
  link : Link
  program : Study
  scholarshipFor170b1Aii : Nat
  deriving Repr,ToJson,FromJson
def supportDollars (x : StudentGrant) := scholarshipSupport x.link x.program x.scholarshipFor170b1Aii
theorem student_support (x : StudentGrant) (n : Nat) :
    some (supportDollars x) = some n ↔
     (directChild x.link ∧ 5 ≤ (studyMonths x.program).length ∧ n = 0) ∨
     ((¬directChild x.link ∨ (studyMonths x.program).length < 5) ∧ n = x.scholarshipFor170b1Aii) := by
  simp [supportDollars,scholarshipSupport,studying];grind
structure SourcesOfSupport where
  childOfRemarriedParent : Bool
  ownNonspousal : Nat
  newSpouse : Nat
  potentialAlimonySupport : Nat
  payment : SpousalPayment
  deriving Repr,ToJson,FromJson
def paidSupport (q : SourcesOfSupport) :=
  attributedSupport q.childOfRemarriedParent true
   (q.ownNonspousal + paidForSupport q.payment q.potentialAlimonySupport) q.newSpouse
theorem count_and_attribute (q : SourcesOfSupport) (n : Nat) :
   some (paidSupport q) = some n ↔
    n+(if q.payment.cash ∧ q.payment.forSpouseUnder121d3CInstrument ∧
       (q.payment.legallySeparatedUnderDecree → ¬q.payment.sameHouseholdWhenPaid) ∧
       ¬q.payment.liabilityAfterDeathIncludingSubstitute then q.potentialAlimonySupport else 0)
       = q.ownNonspousal+q.potentialAlimonySupport+(if q.childOfRemarriedParent then q.newSpouse else 0) := by
   simp [paidSupport,attributedSupport,paidForSupport,alimony152,validHouseholds];grind
def workshopIncome (duration : Nat) : WorkshopPay :=
 ⟨⟨true,true,false,duration,true⟩,true,.charity501c3 true,true,true,1700,5199⟩
end TaxLaw.ParentLaw
