import TaxLaw.StateFunds
namespace TaxLaw.Payroll
open Lean SourceReading

inductive Selling where
  | licensedRealty | resaleAtHomeAllowedBasis | consumerAwayFromStore | newsDelivery | other
  deriving DecidableEq
structure SaleContract where
  work : Selling
  substantiallyOutputBased : Bool
  writtenFederalNonemployeeClause : Bool
  forSubtitleAAnd401c1 : Bool
def specialSeller (v : SaleContract) :=
  !v.forSubtitleAAnd401c1 && v.work != .other && v.substantiallyOutputBased &&
       v.writtenFederalNonemployeeClause
def salesperson : Article "US:3508" :=
  ⟨direct specialSeller (fun _ => ("not employee","not employer"))⟩
structure Referral where
  childAgedOrDisabledCare : Bool
  businessOfConnecting : Bool
  receivesSalary : Bool
  paysSalary : Bool
  compensatedByFee : Bool
def agencyOnly (q : Referral) :=
  q.businessOfConnecting && q.childAgedOrDisabledCare && !q.receivesSalary &&
      !q.paysSalary && q.compensatedByFee
def sitter : Article "US:3506" :=
  ⟨direct agencyOnly (fun _ => ("not employee of referral agency","agency not employer"))⟩
theorem receives_pay (q : Referral) (h : q.receivesSalary) :
    agencyOnly q = false := by simp [agencyOnly,h]

structure Picture where
  suitable168ProductionUnaffiliatedClient : Bool
  writtenClientServicesContract : Bool
  unconditionalPayPromised : Bool
  controlsAndPaysFromOwnFunds : Bool
  signatoryCBA : Bool
  treatsSubstantiallyAllAsEmployees : Bool
  toWorkers3121 : Nat
  total3121 : Nat
  allPaidThisWorker : Nat
def project (q : Picture) :=
  q.suitable168ProductionUnaffiliatedClient && q.writtenClientServicesContract &&
  q.unconditionalPayPromised && q.controlsAndPaysFromOwnFunds && q.signatoryCBA &&
  q.treatsSubstantiallyAllAsEmployees && q.allPaidThisWorker ≤ q.toWorkers3121 &&
  q.toWorkers3121 ≤ q.total3121 && q.total3121 > 0 && 5*q.toWorkers3121 ≥ 4*q.total3121
def screenWorker : Article "US:3512" :=
  ⟨direct project (fun q => (min 176100 q.allPaidThisWorker,min 7000 q.allPaidThisWorker))⟩

structure Responsibility where
  controller : Nat
  servicesFor : Nat
  wagePayerForForeignNontrade : Option Nat
def employerOf (q : Responsibility) (wageDefinitionOnly : Bool) :=
  if wageDefinitionOnly then q.servicesFor else q.wagePayerForForeignNontrade.getD q.controller
def chapter24 : Article "US:3401" :=
  ⟨direct (fun _ : Responsibility => true) (fun q => (employerOf q true,employerOf q false))⟩
structure Agent where
  wageControlCustodyOrPays : Bool
  designatedForThisAct : Bool
  regulationsAssumePenalty : Bool
  originalReleasedByRegulation : Bool
def payrollAgent : Article "US:3504" :=
  ⟨direct (fun a : Agent => a.wageControlCustodyOrPays && a.designatedForThisAct)
    (fun a => (a.regulationsAssumePenalty,!a.originalReleasedByRegulation))⟩
def disallowed : Article "US:3502" :=
  ⟨direct (fun x : Nat × Nat × Bool =>
       x.1 == 24 || (!x.2.2 && [3101,3201,3211].contains x.1))
    (fun x => x.2.1)⟩

structure Reclassify where
  wages3401 : Nat
  imposedEmployeeCents : Nat
  imposedEmployerCents : Nat
  employeeTaxIndependentlyEstablishedFailureBecauseTreatedAsNotEmployee : Bool
  disregardedIntentionally : Bool
  withheldIncomeButNotFICA : Bool
  statutory3121d3 : Bool
  compliedInformationWithOwnClassification : Bool
  reasonableCauseWithoutWillfulNeglect : Bool
  deriving Repr, ToJson, FromJson
structure Reclassified where
  incomeCents : Nat
  ficaEmployeeCents : Option Nat
  unchangedEmployerFICACents : Nat
  employerCanRecoverDeterminedFromEmployee : Bool
  ordinaryPaidByEmployeeRelief3402d : Bool
  deriving DecidableEq, Repr, ToJson
def useReduced (q : Reclassify) :=
  q.employeeTaxIndependentlyEstablishedFailureBecauseTreatedAsNotEmployee &&
      !q.disregardedIntentionally && !q.withheldIncomeButNotFICA
def assessments (q : Reclassify) : Reclassified :=
  let n := if q.compliedInformationWithOwnClassification || q.reasonableCauseWithoutWillfulNeglect
           then 1 else 2
  let employeePart := if q.statutory3121d3 then none else some ((n*q.imposedEmployeeCents+2)/5)
  ⟨tax q.wages3401 (150*n),employeePart,q.imposedEmployerCents,false,false⟩
def adjusted3509 : Article "US:3509" := ⟨direct useReduced assessments⟩
def classifyFailure (u : Reclassify) : Except String Reclassified :=
  if useReduced u then .ok (assessments u)
  else .error "Reduced assessment unavailable. Determine liability under the otherwise applicable rules."
def wrongClass (filed cause : Bool) : Reclassify :=
  ⟨100000,765000,765000,true,false,false,false,filed,cause⟩
theorem deliberate (v : Reclassify) (h : v.disregardedIntentionally = true) :
    (classifyFailure v).toOption = none := by simp [classifyFailure,useReduced,h,Except.toOption]
theorem separate_responsibility (v : Reclassify) :
    (assessments v).unchangedEmployerFICACents = v.imposedEmployerCents ∧
    (assessments v).employerCanRecoverDeterminedFromEmployee = false := ⟨rfl,rfl⟩
end TaxLaw.Payroll
