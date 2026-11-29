import TaxLaw.DirectPolicy
namespace TaxLaw.Insurers
open Lean SourceReading
open California (Date)

inductive Covering where
  | policyOrFixedPaymentProvider | employer | employeeOrganization
  | multiEmployerJointMEWAorVEBA | ruralCooperative | s501c6
  deriving Repr, ToJson, FromJson, DecidableEq
inductive Program where
  | medicare | medicaidOrCHIP | armedForcesVeteransFederalNonPolicy
  | federalTribalNonPolicy | otherPublic | privatePlan
  deriving Repr, ToJson, FromJson, DecidableEq
def excludedProgram (p : Program) := p != .otherPublic && p != .privatePlan

def payerPCOR : Covering → String
  | .policyOrFixedPaymentProvider => "issuer or deemed issuer"
  | .employer => "employer"
  | .employeeOrganization => "employee organization"
  | .multiEmployerJointMEWAorVEBA => "representative body"
  | .ruralCooperative => "cooperative or association"
  | .s501c6 => "sponsor identified under regulations"

structure PlanFee where
  kind : Covering
  coveredAccidentOrHealthIncludingResidentOrPossession : Bool
  substantiallyAllExceptedBenefits : Bool
  atLeastPartNonPolicy : Bool
  program : Program
  yearEnd : Date
  averageLivesNumerator : Nat
  averageLivesDenominator : Nat
  validMethodAndNoOtherOverride : Bool
  deriving Repr, ToJson, FromJson

def issued (x : PlanFee) := x.kind == .policyOrFixedPaymentProvider
def healthFee (x : PlanFee) :=
  (issued x || x.atLeastPartNonPolicy) && !x.substantiallyAllExceptedBenefits &&
    x.coveredAccidentOrHealthIncludingResidentOrPossession && !excludedProgram x.program &&
    20121001 ≤ x.yearEnd.stamp && x.yearEnd.stamp ≤ 20290930
def recognizedPlan (x : PlanFee) :=
  x.validMethodAndNoOtherOverride && x.yearEnd.valid && x.yearEnd.year == 2025 &&
    x.averageLivesDenominator > 0

structure ResearchBill where
  payer : Option String
  ratePerLifeCents : Nat
  dueNominal : Option Date
  feeCents : Nat
  deriving Repr, DecidableEq, ToJson

def pcRate (endDate : Date) := if endDate.stamp < 20251001 then 347 else 384
def research (p : PlanFee) : ResearchBill :=
  if healthFee p then
    let rate := pcRate p.yearEnd
    let d := p.averageLivesDenominator
    ⟨some (payerPCOR p.kind),rate,some ⟨2026,7,31⟩,(rate*p.averageLivesNumerator+d/2)/d⟩
  else ⟨none,0,none,0⟩

def calculatePlanFee (x : PlanFee) : Except String ResearchBill :=
  if recognizedPlan x then .ok (research x)
    else .error "Provide 2025 policy or plan end date, positive denominator, count methodology and status."

def issuerFee : Article "US:4375" := ⟨direct (fun p => recognizedPlan p && issued p) research⟩
def selfFunded : Article "US:4376" := ⟨direct (fun p => recognizedPlan p && !issued p) research⟩
def publicPrograms : Article "US:4377" :=
  ⟨direct (fun _ => true)
    (fun p => (excludedProgram p,"includes possessions and governmental entities; subtitle F applies; no cover over to possessions"))⟩

theorem government_lives (x : PlanFee) (h : excludedProgram x.program) :
    (research x).feeCents = 0 ∧ excludedProgram .otherPublic = false := by
  simp [research,healthFee,h]; decide

def trustFee (october employer exempted : Bool) : PlanFee :=
  ⟨if employer then .employer else .policyOrFixedPaymentProvider,true,false,employer,
   if exempted then .medicaidOrCHIP else .otherPublic,
   if october then ⟨2025,10,1⟩ else ⟨2025,9,30⟩,365000,365,true⟩
end TaxLaw.Insurers
