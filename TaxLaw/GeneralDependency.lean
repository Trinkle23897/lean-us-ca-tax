import TaxLaw.TieOfClaims
namespace TaxLaw.ParentLaw
open Lean
open OrdinaryBase PersonalCredit
-- Support by person after §152(d)(5) and (f)(5) adjustments. The
-- other shares include the subject's own support. Living through
-- the entire year and counted absences are premises here. Custody
-- transfers and the special missing-child rule have separate routes.
structure Claim152 where
  family : Link
  common : SharedHome
  context : ClaimContext
  daysSharingPrincipalAbode : Nat
  age : Nat
  youngerThanEither : Bool
  study : Study
  earnings : WorkshopPay
  support : Shares
  selfSupport : Nat
  priority : Priority
  qualifyingChildOfAnother : Bool
  verifiedFullYearRecordsNoReleaseOrSpecialAbsence : Bool
  deriving Repr,ToJson,FromJson
def tests152 (x : Claim152) := basicChild x.family (x.daysSharingPrincipalAbode ≥ 183)
  (qualifyingAge x.age x.youngerThanEither x.study x.earnings.disability) x.selfSupport
   x.support.total x.context.subjectReturnSameCalendarYear
def conditionsQC (x : Claim152) :=
  (childLineOK x.family ∨ siblingOK x.family) ∧ x.daysSharingPrincipalAbode > 182 ∧
  (permanent22 x.earnings.disability ∨ (x.youngerThanEither ∧
    (x.age < 19 ∨ (x.age < 24 ∧ 5 ≤ (studyMonths x.study).length)))) ∧
   2*x.selfSupport ≤ x.support.total ∧ x.context.subjectReturnSameCalendarYear ≠ .otherJoint
theorem ordinary_child (x : Claim152) : tests152 x ↔ conditionsQC x := by
  simp [tests152,basicChild,linkQC,qualifyingAge,studying,conditionsQC]; grind
def testsRelative (x : Claim152) :=
   !tests152 x && !x.qualifyingChildOfAnother && linkQR x.family x.common &&
    testIncome x.earnings < 5200 && (2*x.support.mine > x.support.total || multiple x.support)
def conditionsQR (x : Claim152) :=
   ¬conditionsQC x ∧ ¬x.qualifyingChildOfAnother ∧
    ((38 ≤ bloodQR x.family ∧ bloodQR x.family ≤ 44) ∨
     (x.common.commonAbodeAndMemberAllYear ∧ ¬x.common.spouseDuringYearIgnoring7703 ∧ ¬x.common.violatesLocalLaw)) ∧
    testIncome x.earnings < 5200 ∧ (x.support.total < 2*x.support.mine ∨ SecuredByGroup x.support)
theorem ordinary_relative (x : Claim152) (f : fullSupport x.support) :
    testsRelative x ↔ conditionsQR x := by
  have m := (group_support x.support _).mp (show testAgreement x.support = some (multiple x.support)
      by simp [testAgreement,f])
  simp [testsRelative,conditionsQR,linkQR,householdOnly,lawfulMember]
  have := ordinary_child x
  grind
def completeRecord (x : Claim152) :=
   x.verifiedFullYearRecordsNoReleaseOrSpecialAbsence && x.daysSharingPrincipalAbode ≤ 365 &&
    (!x.common.commonAbodeAndMemberAllYear || x.daysSharingPrincipalAbode == 365) &&
    fullSupport x.support && x.selfSupport+x.support.mine ≤ x.support.total &&
    (x.study.fullTimeAt170b1Aii ++ x.study.fullTimeInstitutionalFarmWithQualifyingSupervision).all
       (fun i => 1 ≤ i && i ≤ 12)
def commonGate (x : Claim152) := sharedExceptions .pub501 x.context x.family x.common
def consistentRule (x : Claim152) :=
   sharedExceptions .literal x.context x.family x.common == commonGate x
def dependency152 (x : Claim152) : Option (Bool × Bool) :=
 if !completeRecord x || !consistentRule x then none
 else if !commonGate x then some (false,false)
 else if tests152 x then (tiebreak x.priority).map (fun a => (a,false))
 else some (false,testsRelative x)
def EligibleDependent (x : Claim152) (p : Bool × Bool) : Prop :=
  completeRecord x ∧ consistentRule x ∧
   ((¬commonGate x ∧ p = (false,false)) ∨
    (commonGate x ∧
      ((conditionsQC x ∧ validPriorityFacts x.priority ∧ Winning x.priority p.1 ∧ p.2 = false) ∨
       (¬conditionsQC x ∧ p.1 = false ∧ (p.2 = true ↔ conditionsQR x)))))
theorem relation_in_year (x : Claim152) (p : Bool × Bool) :
  dependency152 x = some p ↔ EligibleDependent x p := by
  have r : completeRecord x → (testsRelative x ↔ conditionsQR x) :=
     fun h => ordinary_relative x (by grind [completeRecord])
  have t := ordinary_child x
  obtain ⟨a,b⟩ := p
  simp only [EligibleDependent,dependency152]
  split <;> (try split) <;> (try split) <;>
    simp [Option.map_eq_some_iff,claimant_order] <;> cases a <;> grind
theorem cannot_take_both (x : Claim152) (p : Bool × Bool) (d : dependency152 x = some p) :
   ¬ (p.1 ∧ p.2) := by
  have t := (relation_in_year x p).mp d
  grind [EligibleDependent]
def sharedParent (paid : Nat) : Claim152 :=
  ⟨.parent,⟨false,false,false⟩,⟨false,false,.noJoint,true,true⟩,0,70,false,⟨[],[]⟩,workshopIncome 12,
    (familyShares paid).qualifyingRelative.shares,0,⟨false,100000,.uncontested,none⟩,false,true⟩
def studyingAway (months : List Nat) : Claim152 :=
  {(sharedParent 1000) with
    family := .childLine .adopted 0, daysSharingPrincipalAbode:=365,
    age:=23,youngerThanEither:=true,study:=⟨months,[]⟩,earnings:=workshopIncome 11,
    priority:=⟨true,100000,.uncontested,none⟩,common:=⟨true,false,false⟩,
    context:=⟨false,false,.noJoint,false,true⟩}
end TaxLaw.ParentLaw
