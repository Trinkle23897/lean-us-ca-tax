import TaxLaw.PlanEnroll
import TaxLaw.InterestReturn

namespace TaxLaw.EmployeePlan
open SourceReading Lean

-- Ordinary non-SIMPLE DC plan. Elective deferrals are outside the
-- 25% aggregate employer deduction ceiling (§404(n)), but not the
-- participant's annual additions limit except for §414(v) catch-up.
def annualCeiling (participantCompensation : Nat) := min 70000 participantCompensation
def addition : Article "US:415" :=
  ⟨direct (fun _ => true) (fun c : Nat × Nat => c.2-annualCeiling c.1)⟩

structure Accounts where
  age : Nat
  catchupPermitted : Bool
  eligibleCompensation : Nat
  electiveTraditional : Nat
  electiveRoth : Nat
  employer : Nat
  forfeituresAndAfterTax : Nat
  planAndTestingRegularElectiveCeiling : Nat
  deriving Repr, ToJson, FromJson

def employee (a : Accounts) := a.electiveTraditional + a.electiveRoth
def others (a : Accounts) := a.employer + a.forfeituresAndAfterTax
def ordinaryMax (a : Accounts) :=
  min (min a.planAndTestingRegularElectiveCeiling 23500) (annualCeiling a.eligibleCompensation-others a)
def catchup (a : Accounts) :=
  min (Pension.room401k a.age 100000 a.catchupPermitted-23500)
    (employee a-ordinaryMax a)
def annual (a : Accounts) := others a+employee a-catchup a
def permitted (a : Accounts) :=
  employee a ≤ a.eligibleCompensation && employee a ≤ ordinaryMax a+catchup a &&
    annual a ≤ annualCeiling a.eligibleCompensation

theorem compensation_and_plan (a : Accounts) (h : permitted a = true) :
    employee a ≤ Pension.room401k a.age a.eligibleCompensation a.catchupPermitted ∧
    annual a ≤ 70000 := by
  simp only [permitted,Bool.and_eq_true,decide_eq_true_eq,ordinaryMax,catchup,annualCeiling,
    Pension.room401k] at *
  grind

-- Previous amounts already net of returns. §4972(c)(2) uses the
-- deduction against prior amounts first. Do not include employee wages twice.
structure Contributions where
  evaluatedCompensationByBeneficiary : List Nat
  currentEmployerContributions : Nat
  priorEmployerOverage : Nat
  deriving Repr, ToJson, FromJson
structure Budget where
  maximum : Nat
  allowed : Nat
  usedPriorFor4972 : Nat
  unusedEmployerAmounts : Nat
  extraEmployerTax : Nat
  deriving Repr, ToJson, DecidableEq
def employerCap (z : Contributions) :=
  (z.evaluatedCompensationByBeneficiary.map (min 350000)).sum/4
def deduction (z : Contributions) : Budget :=
  let total := z.priorEmployerOverage+z.currentEmployerContributions
  let cap := employerCap z
  let allowed := min cap total
  let carry := total-allowed
  ⟨cap,allowed,min z.priorEmployerOverage allowed,carry,(carry+5)/10⟩
def deductible : Article "US:404" := ⟨direct (fun _ => true) (fun z => (deduction z).allowed)⟩
def employerExcess : Article "US:4972" :=
  ⟨direct (fun z => decide ((deduction z).unusedEmployerAmounts > 0)) (fun z => (deduction z).extraEmployerTax)⟩
theorem employer_balance (x : Contributions) :
    (deduction x).allowed + (deduction x).unusedEmployerAmounts =
       x.priorEmployerOverage+x.currentEmployerContributions ∧
    (deduction x).allowed ≤ employerCap x ∧
    (x.priorEmployerOverage ≥ employerCap x → (deduction x).usedPriorFor4972 = employerCap x) := by
  simp only [deduction]; omega

structure Job where
  personalBeforeDeferral : Personal.Input
  corporationAfterGrossPayroll : Corp.Corporation2025
  contribution : Accounts
  priorUndeducted : Nat
  soleBeneficiaryNonOwnerOrdinaryQualifiedPlanConformingPayrollConfirmed : Bool
  deriving Repr, ToJson, FromJson
structure Statement where
  catchUp : Nat
  additions415 : Nat
  box1 : Nat
  box5 : Nat
  profitSharing : Budget
  owner : Personal.Output
  company : Corp.Both
  firmIncludingExcise : Int
  deriving Repr, ToJson

def payroll (x : Job) : Except String Statement := do
  let a := x.contribution
  let p := x.personalBeforeDeferral
  let h := p.base.household
  let f := x.corporationAfterGrossPayroll
  let .allHere := f.state.apportionment | throw "Check employer sourcing."
  let wages := a.eligibleCompensation
  if !permitted a then throw "Annual additions or elective limits exceeded. Establish corrective measures."
  if !x.soleBeneficiaryNonOwnerOrdinaryQualifiedPlanConformingPayrollConfirmed ||
      !Retirement.resident p || h.iraContributions != 0 || h.iraDistributions != 0 ||
      h.retirementContributions != 0 || h.head.age != a.age || h.filing != .single ||
      h.wages != (wages:Int) || h.seIncome != 0 || p.wageBases.isSome || p.option.isSome ||
      a.forfeituresAndAfterTax != 0 || (min 350000 wages)%4 != 0 ||
      f.us.retained.isSome || Corp.applicable f.us.group || f.state.solicitation.isSome then
    throw "Use eligible single employee, same gross wage bases and sole-plan compensation divisible by 4, ordinary profit sharing, employer prior carry net of returns. Review AMT, related employers and other plan limitations."
  let box := wages-a.electiveTraditional
  let emp := {h with wages := (box:Int), retirementContributions := (employee a:Int)}
  let r ← Personal.calculate {p with base := {p.base with household := emp},
                                     wageBases := some ⟨⟨min 176100 wages,wages⟩,⟨0,0⟩⟩}
  let b := deduction ⟨[wages],a.employer,x.priorUndeducted⟩
  let firm ← Corp.calculate (Interest.deductCompany f b.allowed b.allowed)
  return ⟨catchup a,annual a,box,wages,b,r,firm,firm.netTax+b.extraEmployerTax⟩

def career (age : Nat) (roth : Bool) (employer : Nat := 40000) (previous : Nat := 0) : Job :=
  let contribution := Pension.room401k age 100000 true
  let a := Accounts.mk age true 100000 (if roth then 0 else contribution)
    (if roth then contribution else 0) employer 0 23500
  ⟨Retirement.forOwner age,Cases.company,a,previous,true⟩
end TaxLaw.EmployeePlan
