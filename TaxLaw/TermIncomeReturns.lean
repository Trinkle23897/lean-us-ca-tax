import TaxLaw.EmployerGroupTerm
import TaxLaw.PayrollTaxReturns

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- For W-2 evidence enter box 12 code C already included in
    reported wages. For a simulated payroll specify an unposted
    benefit taxed as a noncash item on the final check. -/
structure EmployerBenefit where
  employer : Nat
  terms : EmployerTerm
  box12C : Option Nat
  deriving Repr, ToJson, FromJson

def postGroupTerm (job : WageJob) (b : EmployerBenefit) : Option WageJob := do
  guard (b.employer == job.anonymousEmployer && !b.terms.former)
  let n ← lifeReportCents b.terms
  match job.evidence with
  | .statement w _ =>
    guard (b.box12C == some n && n ≤ w.federalIncome && n ≤ w.stateIncome && n ≤ w.medicare &&
      min 17610000 n ≤ w.social)
    pure job
  | .paydays prior outside events =>
    guard b.box12C.isNone
    let last ← events.getLast?
    guard (last.paidOn.month+1 ≥ b.terms.firstMonth+b.terms.level.fullMonths)
    let bases := {last.wages with social := last.wages.social+n,medicare := last.wages.medicare+n}
    let revised := {last with wages := bases,usReportOnly := last.usReportOnly+n,caReportOnly := last.caReportOnly+n}
    return {job with evidence := .paydays prior outside (events.dropLast++[revised])}

def coverWorker (age : Nat) (contracts : List EmployerBenefit) (jobs : List WageJob) :
    Option (List WageJob × EmployeeTermCost) := do
  guard (contracts.all (fun b => b.terms.level.age == age &&
    (jobs.filter (·.anonymousEmployer == b.employer)).length == 1) &&
    (contracts.map (·.employer)).eraseDups.length == contracts.length)
  let employee ← workerTermCost (contracts.map (·.terms))
  let revised ← jobs.mapM (fun j =>
    match contracts.find? (·.employer == j.anonymousEmployer) with
    | none => pure j
    | some b => postGroupTerm j b)
  return (revised,employee)

structure GroupBenefitReturn where
  payroll : WageHousehold
  first : List EmployerBenefit
  spouse : List EmployerBenefit
  currentEmploymentExemptFromSDIAndAllEmployersIncluded : Bool
  deriving Repr, ToJson, FromJson

structure EmployeeBenefitsReturn where
  first : EmployeeTermCost
  spouse : EmployeeTermCost
  w2Cents : PayrollCash
  actualWithholdingCents : PayrollCash
  taxableWages : Nat
  employerFICACents : List Nat
  personal : HomeownerAccount
  deriving Repr, DecidableEq, ToJson

/-- Tax the Pub. 525 employee adjustment as wages on the personal
    return. Retain the actual FICA, SDI and statement bases. Round
    each jurisdiction's adjusted total only after aggregating. -/
def fileTermBenefits (q : GroupBenefitReturn) : Option EmployeeBenefitsReturn := do
  let x := q.payroll
  let a := x.application
  let i := a.income
  let h := i.base.household
  guard (q.currentEmploymentExemptFromSDIAndAllEmployersIncluded && !(q.first++q.spouse).isEmpty &&
    (q.spouse.isEmpty || h.spouse.isSome))
  let (jobs,first) ← coverWorker h.head.age q.first x.first
  let (other,spouse) ← coverWorker ((h.spouse.map (·.age)).getD 0) q.spouse x.spouse
  let reset := {i with base := {i.base with household := {h with wages := 0,wagesSpouse := 0}}}
  let matchFacts ← matchedWageReturn {x with
    first := jobs,spouse := other,application := {a with income := reset}}
  let allJobs := matchFacts.first++matchFacts.spouse
  let work := wagesReported allJobs
  let adjustment := first.adjustWagesCents+spouse.adjustWagesCents
  let wages := Payroll.dollars ((work.federalIncome:Int)+adjustment).toNat
  let ca := Payroll.dollars ((work.stateIncome:Int)+adjustment).toNat
  let partner := Payroll.dollars (((wagesReported matchFacts.spouse).federalIncome:Int)+spouse.adjustWagesCents).toNat
  let r := matchFacts.returnFacts
  let p := r.income
  let before := p.base.household
  guard ((h.wages == 0 || h.wages == wages || h.wages == before.wages) &&
    (h.wagesSpouse == 0 || h.wagesSpouse == partner || h.wagesSpouse == before.wagesSpouse))
  let household := {before with wages,wagesSpouse := partner}
  let adjustments := Personal.supportAdjustment i.base.california.adjustments ((ca:Int)-wages)
  let revised := {p with base := {p.base with household,california := {p.base.california with adjustments}}}
  let taxes ← fileHomeCredits {r with income := revised}
  return ⟨first,spouse,work,taxReported allJobs,wages,allJobs.map (·.employerTaxCents),taxes⟩

def lifeIncomeRule (k : String) (q : GroupBenefitReturn) : Option (Resolution EmployeeBenefitsReturn) := do
  guard (k == "US:79" || k == "US:6052")
  let v ← fileTermBenefits q
  return .onlyWhen true v v

theorem lifeIncome_exact (k : String) (x : GroupBenefitReturn) (v : EmployeeBenefitsReturn) :
    resolve (lifeIncomeRule k) x = some v ↔ permits (lifeIncomeRule k) x v :=
  prescribed_effect _ _ _

def holder45 (jobs : List WageJob) : WageHousehold :=
  let x := annualWorker false jobs
  let a := x.application
  let b := a.income.base
  let income := {a.income with base := {b with household := {b.household with head := ⟨45,false⟩}}}
  {x with application := {a with income}}

def insuredSalary : GroupBenefitReturn :=
  let job := WageJob.mk 1 .privateFirm (.paydays false 0 [wageStub 12 5800]) true
  ⟨holder45 [job],[⟨1,manualLifeExample,none⟩],[],true⟩

def overlappingTerm (month : Nat) : GroupBenefitReturn :=
  let jobs := [physicalW2 1 50000 4500 2000 0,physicalW2 2 30000 2500 1100 0]
  ⟨holder45 jobs,[⟨1,partLife 1,some 0⟩,⟨2,partLife month,some 0⟩],[],true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem active_worker_group_term_wages :
    (fileTermBenefits insuredSalary).map (fun v =>
      (v.w2Cents.federalIncome,v.w2Cents.medicare,v.w2Cents.disability,v.taxableWages)) =
        some (597000,597000,580000,5970) ∧
    (fileTermBenefits insuredSalary).map (·.actualWithholdingCents.federalIncome) =
      (filePayroll insuredSalary.payroll).map (·.withholdingCents.federalIncome) := by decide +kernel

theorem simultaneous_coverage_needs_return_adjustment :
    (fileTermBenefits (overlappingTerm 1)).map (fun r => (r.w2Cents.federalIncome,r.taxableWages)) =
      some (8000000,80027) ∧
    (fileTermBenefits (overlappingTerm 7)).map (·.taxableWages) = some 80000 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
