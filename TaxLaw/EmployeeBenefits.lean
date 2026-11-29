import TaxLaw.EducationBonds

namespace TaxLaw.Fringe
open SourceReading Lean

structure Program where
  separateWrittenEmployeePlan : Bool
  eligibleClassNondiscriminatory : Bool
  ownerAndFamilyExpense : Nat
  employerExpense : Nat
  cashChoice : Bool
  notified : Bool
  deriving Repr, FromJson, ToJson

def openPlan (p : Program) :=
  p.separateWrittenEmployeePlan && p.eligibleClassNondiscriminatory &&
    20*p.ownerAndFamilyExpense ≤ p.employerExpense && !p.cashChoice && p.notified

structure Study where
  us : Program
  ca : Program
  /-- Calendar year 2025 courses. No retained tools, meals, travel or hobbies. -/
  tuitionMaterials : Nat
  ownQualifiedLoan : Nat
  ineligible : Nat
  /-- Additional nonoverlapping §132(j)(8) training, tested against
      the actual primary exclusion in each jurisdiction. -/
  eligibleWorkingFringeUS : Nat
  eligibleWorkingFringeCA : Nat
  deriving Repr, ToJson, FromJson

def Study.total (x : Study) := x.tuitionMaterials + x.ownQualifiedLoan + x.ineligible
def study (state : Bool) (x : Study) :=
  if openPlan (if state then x.ca else x.us) then
    min 5250 (x.tuitionMaterials + if state then 0 else x.ownQualifiedLoan)
  else 0
def additional (state : Bool) (x : Study) :=
  min (x.total-study state x) (if state then x.eligibleWorkingFringeCA else x.eligibleWorkingFringeUS)
def combined (state : Bool) (x : Study) := study state x + additional state x

def assistance : Article "US:127" := ⟨direct (fun x => openPlan x.us) (study false)⟩
def stateStudy : Article "CA:17151" := ⟨direct (fun x => openPlan x.ca) (study true)⟩
def extraEducation : Article "CA:17154" := ⟨direct (fun _ => true) (additional true)⟩

theorem no_overlap (state : Bool) (x : Study) :
    study state x ≤ 5250 ∧ combined state x ≤ x.total := by
  cases state <;> simp only [combined,additional,study,Study.total,Bool.false_eq_true,↓reduceIte] <;>
    split <;> omega

theorem owners_limit (p : Program) (h : p.employerExpense < 20*p.ownerAndFamilyExpense) :
    openPlan p = false := by simp [openPlan,Nat.not_le.mpr h]

structure Menu where
  separateWrittenEmployeePlanCashAndQualified : Bool
  prohibitedDeferralOrInvalidTerms : Bool
  highCompensation : Bool
  discriminatoryEligibilityOrContributions : Bool
  keyEmployee : Bool
  aggregateKeyBenefits : Nat
  aggregateAllBenefits : Nat
  otherwiseTaxableChoice : Nat
  planEndYear : Nat

def denied (x : Menu) :=
  (x.highCompensation && x.discriminatoryEligibilityOrContributions) ||
  (x.keyEmployee && 4*x.aggregateKeyBenefits > x.aggregateAllBenefits)

def receipt (x : Menu) := if denied x then some (x.planEndYear,x.otherwiseTaxableChoice) else none

def cafeteria : Article "US:125" :=
  ⟨checked (fun x => x.separateWrittenEmployeePlanCashAndQualified && !x.prohibitedDeferralOrInvalidTerms)
    denied (fun _ => none) (fun x => some (x.planEndYear,x.otherwiseTaxableChoice)) receipt (fun _ _ => rfl)⟩

theorem key_at_quarter (x : Menu) (ordinary : x.highCompensation = false)
    (equal : 4*x.aggregateKeyBenefits = x.aggregateAllBenefits) : receipt x = none := by
  simp [receipt,denied,ordinary,equal]

inductive Provision
  | meals (onPremises convenience : Bool) (convenienceCount employeesReceiving : Nat)
  | house (onPremises convenience required : Bool)
  | campus (appraisal comparableRent employeeRent : Nat)
  deriving Repr, ToJson, FromJson

def lodging (v : Nat) : Provision → Nat
  | .meals atWork byEmployer n all =>
    if atWork && (byEmployer || 2*n > all) then v else 0
  | .house atWork byEmployer mandatory =>
    if atWork && byEmployer && mandatory then v else 0
  | .campus appraisal compare paid => v - (min ((appraisal+10)/20) compare - paid)

def convenience : Article "US:119" :=
  ⟨direct (fun _ : Nat × Provision => true) (fun x => lodging x.1 x.2)⟩

theorem more_than_half :
    lodging 800 (.meals true false 50 100) = 0 ∧ lodging 800 (.meals true false 51 100) = 800 ∧
    lodging 800 (.meals false true 100 100) = 0 := by decide +kernel

inductive Ride
  | dailyPool (people seatsIncludingDriver : Nat)
  | publicTransit (capacity : Nat) (elementaryOrSecondaryDependent : Bool)
  | privateBus (seats transportMiles totalMiles : Nat) (acquisitionAndElection : Bool)
  | taxiSubscription | bicycle | ferry | rideshareParking | telecommuteCenter | alternativeReducedSolo
  | other
  deriving Repr, ToJson, FromJson

def form : Ride → Bool
  | .dailyPool people seats => people ≤ seats &&
      if seats < 7 then people ≥ 2 else if seats < 16 then people ≥ 7 else people ≥ 16
  | .publicTransit capacity school => capacity ≥ 16 && !school
  | .privateBus s m n e => s ≥ 7 && n > 0 && m ≤ n && 2*m ≥ n && e
  | .other => false
  | _ => true

structure Transport where
  employerForEmployeeInCAExcludingSalary : Bool
  arrangement : Ride
  value : Nat
  deriving Repr, ToJson, FromJson

def ride (x : Transport) := x.employerForEmployeeInCAExcludingSalary && form x.arrangement
def sharing : Article "CA:17149" := ⟨direct ride Transport.value⟩
def cycling : Article "CA:17149.1" :=
  ⟨direct (fun x : Nat × Nat => x.2 ≤ 12) (fun x => min x.1 (20*x.2))⟩

/-- Eligibility, uniform availability, business lines and special
    restrictions are verified before applying these limits. -/
inductive Service
  | noAdditionalCost (inLineNoSubstantialCost : Bool)
  | serviceDiscount (qualified : Bool) (offeredPrice : Nat)
  | propertyDiscount (qualified : Bool) (offeredPrice totalSales totalCost : Nat)
  | workingCondition | deMinimis | retirementAdvice | militaryClosure
  | monthly (commuterOrTransit parking : Nat)
  | eligibleMoving (activeMilitaryPCS : Bool)
  | suspendedBicycle | disqualified

def subsidy (value : Nat) : Service → Nat
  | .noAdditionalCost ok | .eligibleMoving ok => if ok then value else 0
  | .serviceDiscount ok price => if ok then min value ((price+2)/5) else 0
  | .propertyDiscount ok price earned cost => if ok && earned != 0 then
      min value ((2*price*(earned-cost)+earned)/(2*earned)) else 0
  | .monthly a b => min value (min a 325 + min b 325)
  | .suspendedBicycle | .disqualified => 0
  | _ => value

def exclusions : Article "US:132" :=
  ⟨direct (fun _ : Nat × Service => true) (fun x => subsidy x.1 x.2)⟩

theorem separate_limits (v t p : Nat) :
    subsidy v (.monthly t p) ≤ min v 650 ∧ subsidy v (.monthly t 0) ≤ 325 := by
  simp only [subsidy]; omega

end TaxLaw.Fringe
