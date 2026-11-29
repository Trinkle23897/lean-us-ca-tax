import TaxLaw.CareMonths
namespace TaxLaw.JointCondition
open Lean
open TaxCode.Individual
open PersonalCredit (excludable)
open California
structure Payment where
  plan : Program
  employeeIndex : Nat
  planAnnualCap : Nat
  deriving Repr, ToJson, FromJson

structure CareFile where
  before : Personal.Input
  marital : Marital
  people : List Recipient
  entries : List Service
  yearInOrder : List Period
  employeeAssistance : Option Payment
  paidLateUS : Option Arrears
  paidLateState : Option Arrears
  calendarCAResidentSameStatusAndOnlyEarningsFromOrdinaryWages : Bool
  recipientsProvidersAndOtherClaimsAgreeWithFilingAndDocuments : Bool
  onlyTheseExpensesAndPlanServiceYearWithoutForfeitureCarryOrDuplication : Bool
  payrollAndReturnExcludeEntireEmployeeBenefitOnTopOfHeadWages : Bool
  deriving Repr, ToJson, FromJson

def status (x : CareFile) := code2441 x.before.base.household.filing x.marital
def persons (ca : Bool) (x : CareFile) := (x.people.filter (eligibleYear ca)).length
def costs (ca : Bool) (x : CareFile) := x.entries.map (credited ca x.people)

def particulars (p : Recipient) :=
  p.born.valid && p.born.year ≤ 2025 && p.born.month * 100+p.born.day != 229 &&
  (!p.taxpayerSpouse || (!p.qualifyingChild152a1 && !p.dependentIgnoring152b1b2d1B &&
    p.custodialWhen152eApplies.isNone && p.caSpecialChild152f1.isNone)) &&
  p.caSpecialChild152f1.all (fun a => a.supportFromBoth ≤ a.totalSupport)

def careFiling (f : Filing) (m : Marital) :=
  if !m.marriedAtYearEnd || m.decreeDivorceOrSeparateMaintenance then
    f != .mfj && f != .mfs
  else if m.separateReturn then f == .mfs || (f == .hoh && singleForCare m)
  else f == .mfj

def setupOK (x : CareFile) :=
  let h := x.before.base.household
  let w := actuallyPaid x.yearInOrder
  x.calendarCAResidentSameStatusAndOnlyEarningsFromOrdinaryWages &&
  x.recipientsProvidersAndOtherClaimsAgreeWithFilingAndDocuments &&
  x.onlyTheseExpensesAndPlanServiceYearWithoutForfeitureCarryOrDuplication &&
  x.payrollAndReturnExcludeEntireEmployeeBenefitOnTopOfHeadWages &&
  x.yearInOrder.length == 12 && careFiling h.filing x.marital &&
  x.marital.paidHousehold ≤ x.marital.costsHousehold &&
  (!x.marital.maintainsHomeAndQualifyingPersonThereMoreThanHalf ||
    (0 < persons false x && 0 < persons true x)) &&
  x.before.base.california.residence.source?.isNone && x.before.base.california.claims.care.isNone &&
  x.before.credits.excludedDependentCare == 0 && h.childCareExpenses == 0 && h.seIncome == 0 &&
  x.before.child.isNone && h.wages-h.wagesSpouse == w.1 &&
  (if h.filing == .mfj then h.wagesSpouse == w.2 else h.wagesSpouse == 0) &&
  x.people.all particulars && (x.people.filter Recipient.taxpayerSpouse).length ≤ 1 &&
  (x.people.any Recipient.taxpayerSpouse == false || h.filing == .mfj) &&
  x.entries.all (fun s => s.recipient < x.people.length && s.onDate.valid2025 &&
    s.regularHoursClientInHomeEachDay ≤ 24 && (!center s || s.outsideHome)) &&
  x.paidLateUS.all earlierOkay && x.paidLateState.all earlierOkay &&
  (status x != .mfs || (x.paidLateUS.isNone && x.paidLateState.isNone))

structure Award where
  planForThisEmployee : Bool
  highlyPaid : Bool
  groupShare : Nat × Nat
  averageCrossProducts : Nat × Nat
  grossValue : Nat
  excluded : Nat
  taxable : Nat
  deriving DecidableEq, ToJson, Repr

def award (x : CareFile) (a : Payment) (e : Employee) : Award :=
  let f := status x
  let h := earnings f (persons false x) x.yearInOrder
  let eligible := qualifies a.plan e
  let v := min a.planAnnualCap (excludable ⟨f,eligible,h.1,h.2,(costs false x).sum,e.thisPlanTotal⟩)
  ⟨eligible,highly a.plan e,concentration a.plan,comparison a.plan,e.thisPlanTotal,v,e.thisPlanTotal-v⟩

def allCovered (x : CareFile) :=
  !x.yearInOrder.any (fun m => mayDeem (five x.yearInOrder Period.taxpayer) m.taxpayer) &&
  persons true x == persons false x && costs true x == costs false x &&
  (costs false x).sum == (x.entries.map Service.paid).sum

def assisted (x : CareFile) : Except String Award :=
  match x.employeeAssistance with
  | none => .ok ⟨false,false,(0,0),(0,0),0,0,0⟩
  | some a =>
    match a.plan.employees[a.employeeIndex]? with
    | none => .error "Missing benefit recipient"
    | some e =>
      if reviewProgram a.plan e || !allCovered x || e.thisPlanTotal > (costs false x).sum ||
          e.thisPlanTotal != e.allPlanBenefits then
        .error "Verify a single plan, same qualified expenses, federal and state earned income and §129 tests."
      else .ok (award x a e)

theorem reimbursed (x : CareFile) (a : Payment) (e : Employee) :
    let r := award x a e
    r.excluded+r.taxable = r.grossValue ∧
    r.excluded ≤ min (costs false x).sum (min a.planAnnualCap (assistanceCap 2025 (status x))) ∧
    (qualifies a.plan e = false → r.taxable = e.thisPlanTotal) := by
  rw [(benefit_years _).1]
  cases v : qualifies a.plan e <;> simp [award,excludable,v]; omega

theorem no_duplicate_cost (x : CareFile) (r : Award) (h : assisted x = .ok r) (ca : Bool) :
    (costs ca x).sum-r.excluded+r.excluded = (costs ca x).sum ∧
    r.excluded+r.taxable = r.grossValue := by
  cases v : x.employeeAssistance with
  | none =>
    simp [assisted,v] at h
    rw [←h]; simp
  | some a =>
    cases t : a.plan.employees[a.employeeIndex]? with
    | none => simp [assisted,v,t] at h
    | some e =>
      simp [assisted,v,t] at h
      have w := reimbursed x a e
      have b : costs false x = costs true x := by simp [allCovered] at h; grind
      cases ca <;> grind
end TaxLaw.JointCondition
