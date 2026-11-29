import TaxLaw.KeyWorkersAndVesting
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Accounts Budget Contributions)

def classifiedPay (z : Nat × Nat × Bool × Bool) :=
  EmployeePlan.highPay z.1 z.2.1 z.2.2.1 z.2.2.2

theorem ownership_or_last_year (z : Nat × Nat × Bool × Bool) (v : Bool) :
    some (classifiedPay z) = some v ↔
    (v ↔ z.1>500 ∨ (z.2.1>155000 ∧ (z.2.2.1 → z.2.2.2))) := by
  cases v <;> simp [classifiedPay,EmployeePlan.highPay] <;> grind

/-- Ordinary non-SIMPLE profit sharing. After testing the plan
    and compensation, classify the excess as age catch-up. -/
def taxAndAdditions (p : Accounts) : Option (Nat × Nat) :=
  if EmployeePlan.permitted p then some (EmployeePlan.catchup p, EmployeePlan.annual p) else none

def AnnualAdditions (p : Accounts) (v : Nat × Nat) :=
  EmployeePlan.employee p ≤ p.eligibleCompensation ∧
  v.1 = EmployeePlan.employee p-EmployeePlan.ordinaryMax p ∧
  v.1 ≤ Pension.room401k p.age 100000 p.catchupPermitted-23500 ∧
  v.2 ≤ 70000 ∧ v.2 ≤ p.eligibleCompensation ∧
  v.2+v.1 = p.electiveTraditional+p.electiveRoth+p.employer+p.forfeituresAndAfterTax

theorem additions_without_catchup (p : Accounts) (v : Nat × Nat) :
    taxAndAdditions p = some v ↔ AnnualAdditions p v := by
  have accounting (u w reg extra limit wage : Nat) (pair : Nat × Nat) :
      let k := min extra (u-reg)
      let a := w+u-k
      (if u ≤ wage && u ≤ reg+k && a ≤ min limit wage then some (k,a) else none) = some pair ↔
        u ≤ wage ∧ pair.1 = u-reg ∧ pair.1 ≤ extra ∧ pair.2 ≤ limit ∧ pair.2 ≤ wage ∧
          pair.2+pair.1 = u+w := by
    cases pair; simp; grind
  have h := accounting (EmployeePlan.employee p) (EmployeePlan.others p) (EmployeePlan.ordinaryMax p)
    (Pension.room401k p.age 100000 p.catchupPermitted-23500) 70000 p.eligibleCompensation v
  change taxAndAdditions p = some v ↔ _ at h
  simpa only [AnnualAdditions,EmployeePlan.employee,EmployeePlan.others,Nat.add_assoc] using h

def roomAtPay (p : Accounts) : AtLimit :=
  ⟨p.age,.employeesTrust,.standard,p.catchupPermitted,true,true,p.eligibleCompensation,
    min (EmployeePlan.employee p) (EmployeePlan.ordinaryMax p),false⟩

theorem subset_of_extra (p : Accounts) (v : Nat × Nat) (h : AnnualAdditions p v) :
    v.1 ≤ extra25 (roomAtPay p) := by
  simp [extra25,applicableAge,ceiling25,usesSimple,enhanced,roomAtPay,AnnualAdditions,Pension.room401k] at *
  grind

/-- Employer amounts net of returns. Elective deferrals are separate.
    Exclude special §4972(c)(3)–(7) adjustments and §404 special
    plans here. Round the cap down for whole-dollar contributions. -/
def EmployerLiability (x : Contributions) (v : Budget) :=
  let comp := (x.evaluatedCompensationByBeneficiary.map (min 350000)).sum
  4*v.maximum ≤ comp ∧ comp < 4*(v.maximum+1) ∧
  v.allowed+v.unusedEmployerAmounts = x.currentEmployerContributions+x.priorEmployerOverage ∧
  v.allowed ≤ v.maximum ∧ (v.allowed = v.maximum ∨ v.unusedEmployerAmounts = 0) ∧
  v.usedPriorFor4972 = min v.allowed x.priorEmployerOverage ∧
  10*v.extraEmployerTax ≤ v.unusedEmployerAmounts+5 ∧
  v.unusedEmployerAmounts < 10*v.extraEmployerTax+5

theorem employer_prior_first (x : Contributions) (v : Budget) :
    some (EmployeePlan.deduction x) = some v ↔ EmployerLiability x v := by
  cases v
  simp [EmployeePlan.deduction,EmployeePlan.employerCap,EmployerLiability]
  omega

def payInputs (x : EmployeePlan.Job) : Personal.Input :=
  let p := x.personalBeforeDeferral
  let z := x.contribution
  let emp := {p.base.household with
    wages := (↑(z.eligibleCompensation-z.electiveTraditional):Int),
    retirementContributions := EmployeePlan.employee z}
  {p with
    base := {p.base with household := emp},
    wageBases := some ⟨⟨min 176100 z.eligibleCompensation,z.eligibleCompensation⟩,⟨0,0⟩⟩}

def employerInputs (x : EmployeePlan.Job) : Contributions :=
  ⟨[x.contribution.eligibleCompensation],x.contribution.employer,x.priorUndeducted⟩

def PayStatements (x : EmployeePlan.Job) (t : EmployeePlan.Statement) :=
  AnnualAdditions x.contribution (t.catchUp,t.additions415) ∧
  EmployerLiability (employerInputs x) t.profitSharing ∧
  t.box1 + x.contribution.electiveTraditional = t.box5 ∧
  t.box5 = x.contribution.eligibleCompensation ∧
  Personal.calculate (payInputs x) = .ok t.owner ∧
  Corp.calculate (Interest.deductCompany x.corporationAfterGrossPayroll t.profitSharing.allowed
      t.profitSharing.allowed) = .ok t.company ∧
  t.firmIncludingExcise = t.company.netTax + t.profitSharing.extraEmployerTax

def seniorPay (age : Nat) : Accounts := (EmployeePlan.career age false).contribution
end TaxLaw.RetirementLaw
