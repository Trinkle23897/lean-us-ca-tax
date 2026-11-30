import TaxLaw.GroundsForExclusion
namespace TaxLaw.EntityIncomeLaw
open Lean
structure CoveredWorker where
   serviceYears : Nat
   age : Nat
   seasonalOrLessThanHalfTime : Bool
   excludedUnderBargainedBenefitsOfUnit : Bool
   nonresidentAlien : Bool
   employerUSSourceEarnedIncome : Nat
   deriving Repr,FromJson,ToJson
def mayExclude (w : CoveredWorker) :=
   w.serviceYears<3 || w.age<21 || w.seasonalOrLessThanHalfTime ||
     w.excludedUnderBargainedBenefitsOfUnit || (w.nonresidentAlien && w.employerUSSourceEarnedIncome==0)
theorem may_omit_worker (w : CoveredWorker) (v : Bool) :
    some (mayExclude w)=some v ↔
    (v ↔ w.serviceYears≤2 ∨ w.age≤20 ∨ w.seasonalOrLessThanHalfTime ∨
       w.excludedUnderBargainedBenefitsOfUnit ∨ (w.nonresidentAlien ∧ w.employerUSSourceEarnedIncome=0)) := by
    simp [mayExclude];grind

structure BenefitClass where
   classificationApprovedBySecretaryWith414q : Bool
   passesBenefitTest : Bool
   onlyObjectionUniformRelationToTotalBasicOrRegularCompensation : Bool
   lifeDisabilitySeveranceOrSupplementalUnemployment : Bool
   otherChapterNondiscriminationTest : Option Bool
   testedUnder79d : Bool
   greatest414sCompensation : Nat
   deriving Repr,FromJson,ToJson

def benefitsPass (x : BenefitClass) :=
    x.otherChapterNondiscriminationTest.getD
       (x.classificationApprovedBySecretaryWith414q &&
        (x.passesBenefitTest || (x.lifeDisabilitySeveranceOrSupplementalUnemployment &&
         x.onlyObjectionUniformRelationToTotalBasicOrRegularCompensation))) &&
    (x.testedUnder79d || x.greatest414sCompensation≤350000)

structure BenefitPlan where
    veba : Bool
    partOfPlan : Bool
    employerPlan : Bool
    ca23701q : Bool
    supplementalTrust : Bool
    acceptedCollectiveAgreementAndGoodFaith : Bool
    employerElectedToGroupOwnMultiplePlans : Bool
    allClassesAfterAnyGrouping : List BenefitClass
    timelyUSNoticeOrLatePeriodAfterNotice : Bool
    filed505cNotice : Bool
    duplicateToFTBSameTimeAndManner : Bool
    deriving Repr,FromJson,ToJson

def underPlan (ca : Bool) (q : BenefitPlan) :=
   if ca then q.employerPlan && (q.veba || q.ca23701q) else q.veba && q.partOfPlan

def noticeRuleMet (ca : Bool) (q : BenefitPlan) :=
   if ca then !q.filed505cNotice || q.duplicateToFTBSameTimeAndManner
   else !(q.veba || q.supplementalTrust) ||
     (q.filed505cNotice && q.timelyUSNoticeOrLatePeriodAfterNotice)

structure PlanObligations where
   discriminationPrecludesExemption : Bool
   noticeRuleSatisfied : Bool
   mayTestPlansTogether : Bool
   deriving Repr,ToJson,DecidableEq

/-- The state notice result concerns furnishing the copy only. -/
def benefits (ca : Bool) (q : BenefitPlan) : PlanObligations :=
   ⟨underPlan ca q && !q.acceptedCollectiveAgreementAndGoodFaith &&
       !q.allClassesAfterAnyGrouping.all benefitsPass,
     noticeRuleMet ca q,q.employerElectedToGroupOwnMultiplePlans⟩

theorem discrimination_and_notification (ca : Bool) (q : BenefitPlan) (v : PlanObligations) :
    some (benefits ca q)=some v ↔
     (v.discriminationPrecludesExemption ↔
        underPlan ca q ∧ ¬q.acceptedCollectiveAgreementAndGoodFaith ∧
         ¬(∀ z∈q.allClassesAfterAnyGrouping,benefitsPass z=true)) ∧
     (v.noticeRuleSatisfied ↔
        (if ca then (q.filed505cNotice → q.duplicateToFTBSameTimeAndManner)
         else ((q.veba ∨ q.supplementalTrust) →
              q.filed505cNotice ∧ q.timelyUSNoticeOrLatePeriodAfterNotice))) ∧
     v.mayTestPlansTogether=q.employerElectedToGroupOwnMultiplePlans := by
     rw [←List.all_eq_true]
     unfold benefits
     generalize q.allClassesAfterAnyGrouping.all benefitsPass = tests
     have note : noticeRuleMet ca q ↔
        (if ca then (q.filed505cNotice → q.duplicateToFTBSameTimeAndManner)
         else ((q.veba ∨ q.supplementalTrust) →
              q.filed505cNotice ∧ q.timelyUSNoticeOrLatePeriodAfterNotice)) := by
        cases ca <;> simp [noticeRuleMet] <;> grind
     rw [←note]
     cases v; simp; grind

theorem cap_and_class_exceptions (z : BenefitClass) :
   benefitsPass z ↔ (z.greatest414sCompensation≤350000 ∨ z.testedUnder79d) ∧
      (z.otherChapterNondiscriminationTest=some true ∨
       (z.otherChapterNondiscriminationTest=none ∧ z.classificationApprovedBySecretaryWith414q ∧
         (z.passesBenefitTest ∨ (z.onlyObjectionUniformRelationToTotalBasicOrRegularCompensation ∧
            z.lifeDisabilitySeveranceOrSupplementalUnemployment)))) := by
    cases h : z.otherChapterNondiscriminationTest <;> simp [benefitsPass,h] <;> grind

def benefitNotice (s : Bool × Nat) := if s.1 then max 19850718 s.2 else s.2

theorem grandfather_notice (s : Bool × Nat) (v : Nat) :
   some (benefitNotice s)=some v ↔
     (s.1 ∧ s.2≤19850718 ∧ v=19850718) ∨ ((¬s.1 ∨ 19850718<s.2) ∧ v=s.2) := by
     simp [benefitNotice];grind

def vebaNotice (pay : Nat) : BenefitPlan :=
   ⟨true,true,true,false,false,false,true,[⟨true,false,true,true,none,false,pay⟩],
      true,true,false⟩
end TaxLaw.EntityIncomeLaw
