import TaxLaw.CheckAlternatives
import TaxLaw.SchoolIdentification
import TaxLaw.CertificateAmounts
import TaxLaw.CredentialStudy
import TaxLaw.EmployeeBenefits

namespace TaxLaw.CheckFederalEducationChanges
open Lean StatutoryCheck

structure Dollars where
  allowed : Nat
  deriving DecidableEq, Repr, ToJson

def amount (v : Nat) : Outcome Dollars := .ordinary ⟨v⟩
open ExclusionLaw

inductive Use529
  | school (x : SchoolDraw)
  | credential (x : Credentialing)
  | toAble (holderOrFamily : Bool) (days : Nat) (amount : Nat) (allOtherContributions : Nat)
  deriving Repr, ToJson, FromJson

def qualified : Use529 → Outcome Dollars
  | .school x => inYear x.date.year (liftAnswer (classroom false x) amount (.needs "Date or prior school withdrawals"))
  | .credential x => inYear x.distribution.year (liftAnswer (recognized false x) amount (.needs "Distribution date"))
  | .toAble family days cash others => amount (if family && days ≤ 60 then min cash (19000 - others) else 0)

def expenses : Use529 → Outcome Dollars → Prop
  | .school x => thisYear x.date.year
    (liftLaw (AppliesToClass false x) amount (.needs "Date or prior school withdrawals"))
  | .credential x => thisYear x.distribution.year
    (liftLaw (fun v => x.distribution.valid ∧
      v = if CredentialExpense x ∧ 20250705 ≤ x.distribution.stamp then x.netCost else 0)
      amount (.needs "Distribution date"))
  | .toAble family days cash others => fun y =>
    if family ∧ days < 61 ∧ others < 19000 then
      ∃ a, others+a = min (others+cash) 19000 ∧ y = amount a
    else y = amount 0

theorem expenses_agree (x : Use529) (y : Outcome Dollars) : qualified x = y ↔ expenses x y := by
  cases x with
  | school x => exact year_agrees _ _ _ y (lift_agrees _ _ _ _ y (two_changes false x))
  | credential x =>
    apply year_agrees _ _ _ y
    apply lift_agrees
    intro v
    simpa using qualified_status false x v
  | toAble f t c b =>
    have h : ∀ a, b < 19000 → (b + a = min (b+c) 19000 ↔ a = min c (19000-b)) := by omega
    by_cases low : b < 19000
    · simp [qualified, expenses, low, h _ low]; grind
    · have z : 19000-b = 0 := by omega
      simp [qualified, expenses, low, z]; grind

def plan := rule expenses qualified expenses_agree (.school (tutor 5 false))

theorem enactment_day :
    qualified (.school (tutor 4 false)) = amount 0 ∧
    qualified (.school (tutor 5 false)) = amount 9800 ∧
    qualified (.credential (exam .requiredTestingObtainOrRetain)) = amount 1850 ∧
    qualified (.toAble true 60 3000 18000) = amount 1000 ∧
    qualified (.toAble true 61 3000 18000) = amount 0 := by decide +kernel

open ParentLaw

def educationID (x : AcademicYear) :=
  inYear x.start.year (liftAnswer (schoolId false x) Outcome.ordinary (.needs "Tax-year start"))
def idLaw (x : AcademicYear) := thisYear x.start.year (liftLaw
  (fun v => years false ⟨x.start,.single,0⟩ ∧ (v = true ↔ educationNumbers false x))
  Outcome.ordinary (.needs "Tax-year start"))

theorem id_agrees (x : AcademicYear) (y : Outcome Bool) : educationID x = y ↔ idLaw x y :=
  year_agrees _ _ _ y (lift_agrees _ _ _ _ y (academic_identification false x))

def tuitionID := rule idLaw educationID id_agrees (academic false)

open PersonalCredit

def takeMCC (x : MortgageCredit) := Outcome.ordinary (useMCC x)
def mccLaw (x : MortgageCredit) := liftLaw (FinancingLaw.oldestFirst x) Outcome.ordinary .outside

theorem mcc_agrees (x : MortgageCredit) (y : Outcome MortgageUsed) : takeMCC x = y ↔ mccLaw x y :=
  lift_agrees (some (useMCC x)) _ Outcome.ordinary .outside y (FinancingLaw.spend_before_carry x)

def mortgage := rule mccLaw takeMCC mcc_agrees (FinancingLaw.carried 4600).1

structure Assistance where
  plan : Fringe.Program
  eligibleTuitionAndMaterials : Nat
  principalAndInterestOnOwnQualifiedLoan : Nat
  deriving Repr, ToJson, FromJson

def employerStudy (x : Assistance) := amount (Fringe.study false
    ⟨x.plan, x.plan, x.eligibleTuitionAndMaterials, x.principalAndInterestOnOwnQualifiedLoan, 0, 0, 0⟩)
def studyLaw (x : Assistance) (y : Outcome Dollars) :=
  let p := x.plan
  if p.separateWrittenEmployeePlan ∧ p.eligibleClassNondiscriminatory ∧
      p.ownerAndFamilyExpense * 100 ≤ 5*p.employerExpense ∧ ¬p.cashChoice ∧ p.notified
  then y = amount (min (x.eligibleTuitionAndMaterials+x.principalAndInterestOnOwnQualifiedLoan) 5250)
  else y = amount 0

theorem study_agrees (x : Assistance) (y : Outcome Dollars) : employerStudy x = y ↔ studyLaw x y := by
  simp [employerStudy, studyLaw, Fringe.study, Fringe.openPlan, Nat.min_comm]; grind

def studentDebt := rule studyLaw employerStudy study_agrees ⟨⟨true,true,400,8000,false,true⟩,1000,5900⟩

end TaxLaw.CheckFederalEducationChanges
