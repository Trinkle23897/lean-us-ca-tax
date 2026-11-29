import TaxLaw.LimitsDuringUnderfunding
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Outlook Condition)
open California (Date)
/-- §432(b). First observed year of deficiency is offset zero
    for the present year. There are distinct tests with and
    without amortization extensions. The 'less than' and 'at
    most' comparisons at 65 percent belong to different tests. -/
def WithinYears (p : Option Nat) (n : Nat) := ∃ i, p=some i ∧ i ≤ n

theorem first_observation_in_window (p : Option Nat) (n : Nat) :
    p.any (· ≤ n) ↔ WithinYears p n := by cases p <;> simp [WithinYears]

def CriticalTest (p : Outlook) :=
   (p.shortAssetsAndContributionsSevenYearsNonforfeitable ∧ p.fundedBP<6500) ∨
    WithinYears p.firstDeficiencyIgnoringExtensions 3 ∨
    (p.fundedBP ≤ 6500 ∧ WithinYears p.firstDeficiencyIgnoringExtensions 4) ∨
    (p.inactiveBenefitPVHigher ∧ p.costAndUnfundedInterestExceedContributions ∧
         WithinYears p.firstDeficiencyIgnoringExtensions 4) ∨
    p.shortAssetsAndContributionsFiveYearsAll

theorem four_routes_to_critical (p : Outlook) :
    EmployeePlan.critical p ↔ CriticalTest p := by
  cases i:p.firstDeficiencyIgnoringExtensions <;> simp [EmployeePlan.critical,CriticalTest,WithinYears,i] <;> grind

def DeclineTest (p : Outlook) :=
   WithinYears p.firstExpectedInsolvency (if p.inactiveCountExceedsTwiceActive ∨ p.fundedBP<8000 then 19 else 14)

def OrdinaryOutlook (p : Outlook) :=
   ¬CriticalTest p ∧ ¬p.timelyElectionProjectedCriticalFive ∧ ¬p.previouslyNotAtRiskAndNormalProjectedYearTen

def FundingOutlook (p : Outlook) : Condition → Prop
  | .declining => CriticalTest p ∧ DeclineTest p
  | .criticalPlan => (CriticalTest p ∧ ¬DeclineTest p) ∨
                       (¬CriticalTest p ∧ p.timelyElectionProjectedCriticalFive)
  | .serious => OrdinaryOutlook p ∧ p.fundedBP<8000 ∧ WithinYears p.firstDeficiencyWithExtensions 6
  | .endangered => OrdinaryOutlook p ∧
     ((p.fundedBP<8000 ∧ ¬WithinYears p.firstDeficiencyWithExtensions 6) ∨
      (p.fundedBP≥8000 ∧ WithinYears p.firstDeficiencyWithExtensions 6))
  | .normal => ¬CriticalTest p ∧ ¬p.timelyElectionProjectedCriticalFive ∧
     (p.previouslyNotAtRiskAndNormalProjectedYearTen ∨ (p.fundedBP≥8000 ∧ ¬WithinYears p.firstDeficiencyWithExtensions 6))

theorem critical_before_endangered (p : Outlook) (v : Condition) :
    some (EmployeePlan.evaluate p)=some v ↔ FundingOutlook p v := by
  have d : p.firstExpectedInsolvency.any
      (· ≤ if p.inactiveCountExceedsTwiceActive || p.fundedBP<8000 then 19 else 14) ↔ DeclineTest p := by
    rw [first_observation_in_window]; simp [DeclineTest]
  cases v <;> simp [EmployeePlan.evaluate,FundingOutlook,OrdinaryOutlook,←four_routes_to_critical,←d,
                      ←first_observation_in_window] <;> grind

structure CoveredContribution where
  outlook : Outlook
  initialCriticalYear : Bool
  originalDollars : Nat
  notice : Date
  on : Date
  consistentAgreementEffective : Option Date
  deriving Repr, ToJson, FromJson

def inSurcharge (p : CoveredContribution) :=
   (California.Statute.plusDays 30 p.notice).stamp ≤ p.on.stamp &&
    p.consistentAgreementEffective.all (fun d => p.on.stamp < d.stamp)

def extraContribution (p : CoveredContribution) : Option Nat :=
   if p.notice.valid && p.on.valid2025 && p.consistentAgreementEffective.all Date.valid then
      some (EmployeePlan.surcharge (EmployeePlan.evaluate p.outlook) p.initialCriticalYear
                       (if inSurcharge p then p.originalDollars else 0))
   else none

def CoveredByRehab (p : CoveredContribution) :=
   (CriticalTest p.outlook ∨ p.outlook.timelyElectionProjectedCriticalFive) ∧
   (California.Statute.plusDays 30 p.notice).stamp ≤ p.on.stamp ∧
   ∀ d, p.consistentAgreementEffective=some d → p.on.stamp < d.stamp

theorem paid_to_plan_without_accrual (p : CoveredContribution) (v : Nat) :
    extraContribution p = some v ↔ p.notice.valid ∧ p.on.valid2025 ∧
     p.consistentAgreementEffective.all Date.valid ∧
       (¬CoveredByRehab p → v=0) ∧
       (CoveredByRehab p → v=(if p.initialCriticalYear then 5 else 10)*p.originalDollars) := by
  have h : EmployeePlan.rehab (EmployeePlan.evaluate p.outlook) ↔
      CriticalTest p.outlook ∨ p.outlook.timelyElectionProjectedCriticalFive := by
    have status := (critical_before_endangered p.outlook _).mp rfl
    cases c:EmployeePlan.evaluate p.outlook <;> simp [EmployeePlan.rehab,FundingOutlook,OrdinaryOutlook,c] at * <;> grind
  have combined : CoveredByRehab p ↔ EmployeePlan.rehab (EmployeePlan.evaluate p.outlook) ∧ inSurcharge p := by
    cases e:p.consistentAgreementEffective <;> simp [CoveredByRehab,h,inSurcharge,e]
  simp [extraContribution,EmployeePlan.surcharge,combined];grind

def firstCritical (bp : Nat) : Outlook := ⟨bp,false,false,some 4,some 5,false,false,false,false,false,some 18⟩
def unionDues (day : Nat) : CoveredContribution :=
   ⟨firstCritical 6500,true,2500,⟨2025,4,1⟩,⟨2025,5,day⟩,some ⟨2025,5,4⟩⟩
end TaxLaw.RetirementLaw
