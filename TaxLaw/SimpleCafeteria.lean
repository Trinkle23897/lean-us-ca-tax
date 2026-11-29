import TaxLaw.SmallEmployer
namespace TaxLaw.ExclusionLaw
open Lean
structure Simplicity where
 eligibleCafeteriaPlanAndCompleteRecords : Bool
 employer : SimpleOffer
 design : Design
 employees : List PlanEntry
 deriving Repr,ToJson,FromJson

-- The defined uniform share is guaranteed independent of the
-- employee's salary reduction. Extra benefits may be provided.
def simpleYear (x : Simplicity) :=
 x.eligibleCafeteriaPlanAndCompleteRecords && qualifiesEmployer x.employer &&
   validDesign x.design && x.employees.all (eachOffer x.design)
def EligibleForRelief (x : Simplicity) : Prop :=
 x.eligibleCafeteriaPlanAndCompleteRecords ∧ Offering x.employer ∧
 (x.design.minimumAge≤21 ∧ x.design.minimumServiceMonths≤12) ∧
 (match x.design.terms with
   | .uniform rate => rate≥200
   | .matchFormula uniform => uniform=true) ∧
 (∀ e∈x.employees, Provided x.design e)

theorem every_employee (x : Simplicity) (v : Bool) :
 some (simpleYear x)=some v ↔ (v=true ↔ EligibleForRelief x) := by
 have q:=(small_or_continuing x.employer _).mp rfl
 cases h : x.design.terms <;>
   simp [simpleYear,EligibleForRelief,validDesign,participation,← q,h,sameAnswer v,and_assoc]
inductive Test125
 | b125 | d79 | h105 | d129 (paragraphNumber : Nat) | other
 deriving DecidableEq,Repr,ToJson,FromJson
def safeYear (y : Simplicity × Test125) : Bool :=
 simpleYear y.1 && match y.2 with
 | .other => false
 | .d129 k => [2,3,4,8].contains k
 | _ => true
theorem limits_on_relief (x : Simplicity × Test125) (v : Bool) :
 some (safeYear x)=some v ↔ (v=true ↔ EligibleForRelief x.1 ∧
 x.2 ∈ [.b125,.d79,.h105,.d129 2,.d129 3,.d129 4,.d129 8]) := by
 have q:=(every_employee x.1 _).mp rfl
 cases h : x.2 <;> simp [sameAnswer v,safeYear,q,h]
def safeMatching (pay : Nat) : Simplicity :=
 let e:=PlanEntry.mk 1000 21 12 false true true false 40000 900 pay
 ⟨true,employed 47999,⟨.matchFormula true,21,12⟩,[e]⟩

-- Separate §125(g)(3) entry and (g)(2) benefit tests.
-- Group figures use §414(b),(c),(m).
structure PlanHealth where
  includesForEachSimilarlySituated : Nat
  majorityHighlyPaidCoverage : Nat
  highestCoverage : Nat
  deriving Repr,ToJson,FromJson
structure EqualTreatment where
  section410b2AiGroup : Bool
  sameServiceRequirement : Bool
  maximumServiceMonths : Nat
  otherwiseEligibleAdmittedByNextPlanStartExceptSeparated : Bool
  healthAndUniformExcessRelativeToCompensation : Bool
  everyCategory : List PlanHealth
  deriving Repr,ToJson,FromJson
def minimumHealth (x : PlanHealth) :=
 x.includesForEachSimilarlySituated==x.majorityHighlyPaidCoverage ||
    4*x.includesForEachSimilarlySituated≥3*x.highestCoverage
def safeEqual (x : EqualTreatment) :=
 (x.section410b2AiGroup && x.sameServiceRequirement && x.maximumServiceMonths≤36 &&
     x.otherwiseEligibleAdmittedByNextPlanStartExceptSeparated,
  x.healthAndUniformExcessRelativeToCompensation && x.everyCategory.all minimumHealth)
def EqualEligibility (x : EqualTreatment) : Prop :=
 x.section410b2AiGroup ∧ x.sameServiceRequirement ∧ x.maximumServiceMonths≤36 ∧
    x.otherwiseEligibleAdmittedByNextPlanStartExceptSeparated
def EqualHealth (x : EqualTreatment) : Prop :=
 x.healthAndUniformExcessRelativeToCompensation ∧ ∀ c∈x.everyCategory,
   c.includesForEachSimilarlySituated=c.majorityHighlyPaidCoverage ∨
   3*c.highestCoverage≤4*c.includesForEachSimilarlySituated
theorem separate_tests (x : EqualTreatment) (v : Bool × Bool) :
 some (safeEqual x)=some v ↔ (v.1=true ↔ EqualEligibility x) ∧ (v.2=true ↔ EqualHealth x) := by
 rcases v with ⟨a,b⟩
 simp [safeEqual,minimumHealth,EqualEligibility,EqualHealth,sameAnswer a,sameAnswer b,and_assoc]

def medicalPlan (n : Nat) : EqualTreatment := ⟨true,true,36,true,true,[⟨n,7800,10000⟩]⟩
end TaxLaw.ExclusionLaw
