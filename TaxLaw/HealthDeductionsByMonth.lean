import TaxLaw.RestrictedOutlays
import TaxLaw.MedicalReturn
namespace TaxLaw.AnnualTaxLaw
open Lean
open Medical
deriving instance Repr, ToJson, FromJson for Expense.Coverage

/-- P.L. 105-277, div. J §2002, used in RTC §17273. -/
def scheduledRate (year : Nat) :=
  if year < 1999 then none else some (if year < 2002 then 60 else if year = 2002 then 70 else 100)

theorem rate_of_earlier_law (year v : Nat) :
    scheduledRate year=some v ↔
      (1999≤year ∧ year≤2001 ∧ v=60) ∨ (year=2002 ∧ v=70) ∨ (2003≤year ∧ v=100) := by
  simp [scheduledRate];grind

/-- Separate account for a single insurance category and supporting
    trade. Eligible LTC premiums have already been capped. -/
def unsubsidized : List (Nat × Bool) → Nat
  | [] => 0
  | (_,true)::more => unsubsidized more
  | (n,false)::more => n+unsubsidized more

theorem premium_months (xs : List (Nat × Bool)) :
    (xs.map (fun (premium,available) => if available then 0 else premium)).sum = unsubsidized xs := by
   induction xs with
   | nil => rfl
   | cons x xs ih =>
     obtain ⟨p,b⟩ := x
     cases b <;> simp [unsubsidized,ih]

def anyMonth (c : Expense.Coverage) :=
  if c.monthlyPaymentsAfterOtherCapsWithSubsidizedPlanEligibility.length = 12 then
    some (Expense.health c) else none

theorem one_trade_through_twelve_months (c : Expense.Coverage) (v : Nat) :
    anyMonth c = some v ↔
      let months := c.monthlyPaymentsAfterOtherCapsWithSubsidizedPlanEligibility
      months.length=12 ∧ v≤unsubsidized months ∧ v≤c.earnedFromSupportingTrade ∧
        (v=unsubsidized months ∨ v=c.earnedFromSupportingTrade) := by
  simp only [anyMonth,Expense.health,premium_months]
  split <;> simp_all; omega

def archerResult (a : Archer) : Option Medical.Return :=
   if validMSA a then some (assess a) else none

theorem shared_return_different_penalty (a : Archer) (t : Medical.Return) :
    archerResult a=some t ↔
      a.coverage.length=12 ∧ a.own*1200≤contributionCeiling1200ths a ∧
      t.deductible=a.own ∧ t.taxable+a.medical=a.distribution ∧
      a.after65DeathOrDisability≤t.taxable ∧
      t.addFederal=(t.taxable-a.after65DeathOrDisability+2)/5 ∧
      t.addCalifornia=(t.taxable-a.after65DeathOrDisability+4)/8 := by
  rcases t with ⟨p,t,f,c⟩
  simp [archerResult,validMSA,assess]; omega

def planTest (x : Month) := hdhp true x

theorem archer_plan_2025 (x : Month) (v : Bool) :
    some (planTest x)=some v ↔ (v=true ↔ x.otherPlanTestsSatisfied ∧
     ¬x.medicareOrDisqualifyingCoverage ∧
     ((x.coverage=.individual ∧ 2850≤x.deductible ∧ x.deductible≤4300 ∧ x.maximumOOP≤5700) ∨
      (x.coverage=.family ∧ 5700≤x.deductible ∧ x.deductible≤8550 ∧ x.maximumOOP≤10500))) := by
  cases h : x.coverage <;> cases v <;> simp [planTest,hdhp,h] <;> grind

def msaTaxYear (q : Bool × Nat × Nat) :=
  q.1 && q.2.1==q.2.2

theorem actual_year_of_payment (q : Bool × Nat × Nat) (v : Bool) :
    some (msaTaxYear q)=some v ↔ (v=true ↔ q.1 ∧ q.2.1=q.2.2) := by
  cases v <;> simp [msaTaxYear] <;> grind

def partialCoverage : Expense.Coverage :=
  ⟨5000,List.replicate 7 (800,true)++List.replicate 5 (800,false)⟩
end TaxLaw.AnnualTaxLaw
