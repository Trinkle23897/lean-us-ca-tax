import TaxLaw.InjuryCompensation

namespace TaxLaw.HealthPay
open SourceReading Lean

/-- Apply before counting. §414 groups aggregated, optional
    §105(h)(3)(B) exclusions and §1.105-11 rules confirmed separately. -/
structure Coverage where
  count : Nat
  eligible : Nat
  covered : Nat
  classificationApproved : Bool
  deriving Repr, ToJson, FromJson

def openPlan (x : Coverage) :=
  x.classificationApproved || 10*x.covered ≥ 7*x.count ||
    (10*x.eligible ≥ 7*x.count && 5*x.covered ≥ 4*x.eligible)

structure Employee where
  topFiveOfficer : Bool
  ownershipBps318 : Nat
  rank : Nat
  rankedEmployees : Nat
  deriving Repr, ToJson, FromJson

def highlyPaid (x : Employee) :=
  x.topFiveOfficer || x.ownershipBps318 > 1000 || (x.rank > 0 && x.rank ≤ (x.rankedEmployees+3)/4)

structure Program where
  eligibility : Coverage
  employee : Employee
  selfInsured : Bool
  ownReimbursed : Nat
  ownUnequal : Nat
  groupHighReimbursed : Nat
  groupAllReimbursed : Nat
  groupHighUnequal : Nat
  groupAllUnequal : Nat
  planEnds : Date
  deriving Repr, ToJson, FromJson

def usual (p : Program) := p.ownReimbursed - p.ownUnequal
def top (p : Program) := p.groupHighReimbursed - p.groupHighUnequal
def pool (p : Program) := p.groupAllReimbursed - p.groupAllUnequal
def accurate (p : Program) :=
  let c := p.eligibility
  let x := p.employee
  p.planEnds.valid && 0 < c.covered && c.covered ≤ c.eligible && c.eligible ≤ c.count &&
  x.rank > 0 && x.rank ≤ x.rankedEmployees && x.ownershipBps318 ≤ 10000 &&
  p.ownUnequal ≤ p.ownReimbursed && p.groupHighUnequal ≤ p.groupHighReimbursed &&
  p.groupAllUnequal ≤ p.groupAllReimbursed && p.groupHighUnequal ≤ p.groupAllUnequal &&
  top p ≤ pool p && (if highlyPaid x then p.ownUnequal ≤ p.groupHighUnequal && usual p ≤ top p
                     else p.ownUnequal ≤ p.groupAllUnequal - p.groupHighUnequal && usual p ≤ pool p - top p)

structure Excess where
  unequal : Nat
  otherNumerator : Nat
  otherDenominator : Nat
  inYearContaining : Date
  deriving Repr, DecidableEq, ToJson

def excess (p : Program) : Excess :=
  if p.selfInsured && highlyPaid p.employee then
    if openPlan p.eligibility || pool p == 0 then ⟨p.ownUnequal,0,1,p.planEnds⟩
    else ⟨p.ownUnequal,usual p * top p,pool p,p.planEnds⟩
  else ⟨0,0,1,p.planEnds⟩

theorem pool_limit (p : Program) (ok : accurate p = true) :
    (excess p).otherNumerator ≤ usual p * (excess p).otherDenominator ∧
    (excess p).unequal + usual p ≤ p.ownReimbursed := by
  simp only [accurate,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h : top p ≤ pool p := by omega
  have u := Nat.mul_le_mul_left (usual p) h
  have v : p.ownUnequal + usual p = p.ownReimbursed := by unfold usual; omega
  unfold excess
  split <;> (try split) <;> simp only <;> omega

inductive Reimbursement
  | employeePlan (p : Program)
  | employeeUntaxedFunding (amount : Nat)
  | paidMedical (amount past213 : Nat) (familyOrDependent : Bool) (childAgeAtClose : Option Nat)
      (QSEHRAWithoutEssentialCoverage : Bool)
  | permanentLossOrDisfigurement (amount : Nat) (coveredFamilyByNatureRegardlessOfTime : Bool)
  | railroadSickness (amount workInjury : Nat)

inductive Finding
  | included (amount : Nat)
  | reimbursementBefore105h (amount : Nat)
  | excludedWithoutReducing213 (amount : Nat)
  | addToIncomeAfterReimbursement (amount : Excess)

def admissible : Reimbursement → Bool
  | .employeePlan p => accurate p
  | .paidMedical v past .. => past ≤ v
  | .railroadSickness v job => job ≤ v
  | _ => true

def inclusion : Reimbursement → Finding
  | .employeePlan p => .addToIncomeAfterReimbursement (excess p)
  | .employeeUntaxedFunding v => .included v
  | .paidMedical v past family child blocked =>
    if (family || child.any (· < 27)) && !blocked then .reimbursementBefore105h (v-past) else .included v
  | .permanentLossOrDisfigurement v covered =>
    if covered then .excludedWithoutReducing213 v else .included v
  | .railroadSickness v job => .included (v-job)

def benefits : Article "US:105" := ⟨direct admissible inclusion⟩

inductive Arrangement
  | medical | qualifiedLongTermCareThroughFSA | qsehraWithoutMEC
  | archer (eligible : Bool) (room : Nat)
  | hsa (eligible : Bool) (room : Nat)

structure Premium where
  coveredEmployee : Bool
  coverage : Arrangement
  employerAmount : Nat

structure ExemptPremium where
  excluded : Nat
  reportTotalDeductOnlyWhenPaidNo4980B : Bool
  comparabilityPenaltyCheck : Option String

def coverageEffect (x : Premium) : ExemptPremium :=
  match x.coverage with
  | .medical => ⟨x.employerAmount,false,none⟩
  | .qualifiedLongTermCareThroughFSA | .qsehraWithoutMEC => ⟨0,false,none⟩
  | .archer e room => ⟨if e then min room x.employerAmount else 0,true,some "4980E"⟩
  | .hsa e room => ⟨if e then min room x.employerAmount else 0,true,some "4980G"⟩

def plan : Article "US:106" := ⟨direct Premium.coveredEmployee coverageEffect⟩

structure Analysis where
  high : Bool
  eligibleProgram : Bool
  excessAmount : Excess
  reportDollars : Nat
  deriving Repr, DecidableEq, ToJson

def testProgram (p : Program) : Except String Analysis := do
  if !accurate p then throw "Review benefit pools, ownership, paid rank, eligibility and reporting year"
  let e := excess p
  return ⟨highlyPaid p.employee,openPlan p.eligibility,e,
    e.unequal + (e.otherNumerator + e.otherDenominator/2) / e.otherDenominator⟩

/-- §1.105-11(e)(4) examples 4 and 5 with synthetic headcounts
    producing the given legal findings. -/
def surgery (dental : Nat) : Program :=
  ⟨⟨100,40,40,false⟩,⟨true,0,1,100⟩,true,4500+dental,dental,
     30000+dental,50000+dental,dental,dental,⟨2025,12,31⟩⟩

theorem regulations :
    (testProgram (surgery 0)).toOption.map (·.reportDollars) = some 2700 ∧
    (testProgram (surgery 300)).toOption.map (·.reportDollars) = some 3000 := by decide +kernel

end TaxLaw.HealthPay
