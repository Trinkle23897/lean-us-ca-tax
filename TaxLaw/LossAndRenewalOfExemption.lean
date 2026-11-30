import TaxLaw.ProhibitedExemptTransactions
namespace TaxLaw.EntityIncomeLaw
open Lean
structure Prohibition where
    facts : Proposed
    date : Nat
    transactionYear : Nat
    currentYear : Nat
    yearOfFTBNotice : Option Nat
    purposeOfDivertingFromExemption : Bool
    substantialPartOfIncomeOrCorpus : Bool
    yearOfDenialNotice : Option Nat
    deniedForYear : Option Nat
    filedClaimUnderRulesFollowingDenial : Option Nat
    boardSatisfiedWillNotKnowinglyRepeat : Bool
    deriving Repr,ToJson,FromJson

def effectiveViolation (q : Prohibition) :=
    prohibited q.facts && q.date>(if isSupplemental q.facts then 19601231 else 19510101)

def intentionalDiversion (q : Prohibition) :=
    q.purposeOfDivertingFromExemption && q.substantialPartOfIncomeOrCorpus
def afterNotice (q : Prohibition) := q.yearOfFTBNotice.any (·<q.currentYear)

def deniedThisYear (q : Prohibition) :=
    effectiveViolation q && q.currentYear≥q.transactionYear &&
       (afterNotice q || intentionalDiversion q)

def eligibleToClaim (q : Prohibition) :=
    effectiveViolation q &&
      q.yearOfDenialNotice.any (fun n => q.deniedForYear.any (fun y => y>n))

def benefitRestored (q : Prohibition) :=
    eligibleToClaim q && q.boardSatisfiedWillNotKnowinglyRepeat &&
        q.filedClaimUnderRulesFollowingDenial.any (·<q.currentYear)

structure RevocationTest where
    denialGroundByClassDateAndConduct : Bool
    subjectInYearBeforeRestoration : Bool
    maySeekRelief : Bool
    reinstatedInYear : Bool
    denialInEffect : Bool
    deriving Repr,ToJson,DecidableEq
def violationTest (q : Prohibition) : RevocationTest :=
    ⟨effectiveViolation q,deniedThisYear q,eligibleToClaim q,benefitRestored q,
       deniedThisYear q && !benefitRestored q⟩

theorem class_date_test (q : Prohibition) :
    effectiveViolation q ↔ prohibited q.facts ∧
       ((q.facts.organization.category = .charity ∧ q.date>19510101) ∨
        (q.facts.organization.category = .supplementalTrust ∧ q.date>19601231)) := by
    cases h : q.facts.organization.category <;>
       simp [effectiveViolation,isSupplemental,prohibited,subjectPlan,h]

theorem following_year_or_substantial_intent (q : Prohibition) :
    deniedThisYear q ↔ effectiveViolation q ∧ q.transactionYear≤q.currentYear ∧
     ((∃ y,q.yearOfFTBNotice=some y ∧ y<q.currentYear) ∨
       (q.purposeOfDivertingFromExemption ∧ q.substantialPartOfIncomeOrCorpus)) := by
    cases h : q.yearOfFTBNotice <;> simp [deniedThisYear,intentionalDiversion,afterNotice,h,and_assoc]

theorem relief_requires_later_year (q : Prohibition) :
    benefitRestored q ↔ effectiveViolation q ∧
       (∃ n y,q.yearOfDenialNotice=some n ∧ q.deniedForYear=some y ∧ n<y) ∧
       q.boardSatisfiedWillNotKnowinglyRepeat ∧
       (∃ t,q.filedClaimUnderRulesFollowingDenial=some t ∧ t<q.currentYear) := by
    cases h : q.yearOfDenialNotice <;> cases f : q.deniedForYear <;>
       cases m : q.filedClaimUnderRulesFollowingDenial <;>
       simp [benefitRestored,eligibleToClaim,h,f,m,and_assoc]

theorem denial_and_reestablishment (q : Prohibition) (v : RevocationTest) :
   some (violationTest q)=some v ↔
   v.denialGroundByClassDateAndConduct=effectiveViolation q ∧
   v.subjectInYearBeforeRestoration=deniedThisYear q ∧
   v.maySeekRelief=eligibleToClaim q ∧
   v.reinstatedInYear=benefitRestored q ∧
   (v.denialInEffect ↔ v.subjectInYearBeforeRestoration ∧ ¬v.reinstatedInYear) := by
   cases v; simp [violationTest];grind

structure HeldIncome where
   articleAppliesAnd23701d : Bool
   accumulatedThisAndPriorYears : Nat
   paidOutByClose : Nat
   remainingUnreasonableSizeOrDuration : Bool
   remainingSubstantiallyDiverted : Bool
   remainingInvestmentJeopardizesPurpose : Bool
   deriving Repr,ToJson,FromJson

def retainedIncome (x : HeldIncome) :=
    x.articleAppliesAnd23701d && x.accumulatedThisAndPriorYears>x.paidOutByClose

def disallowedHolding (x : HeldIncome) :=
    x.remainingUnreasonableSizeOrDuration || x.remainingSubstantiallyDiverted ||
       x.remainingInvestmentJeopardizesPurpose

def holdingBar (x : HeldIncome) := retainedIncome x && disallowedHolding x

theorem denied_on_accumulation (x : HeldIncome) (v : Bool) :
    some (holdingBar x)=some v ↔ (v ↔ x.articleAppliesAnd23701d ∧
       x.accumulatedThisAndPriorYears-x.paidOutByClose>0 ∧
       (x.remainingUnreasonableSizeOrDuration ∨ x.remainingSubstantiallyDiverted ∨
        x.remainingInvestmentJeopardizesPurpose)) := by
    simp [holdingBar,retainedIncome,disallowedHolding];grind

def foundAfter (intentional : Bool) (year : Nat) : Prohibition :=
   ⟨relatedBond 25001,20230220,2023,year,some 2023,intentional,true,some 2023,
      some 2024,some 2024,true⟩
end TaxLaw.EntityIncomeLaw
