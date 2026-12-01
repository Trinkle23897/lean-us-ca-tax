import TaxLaw.CheckAlternatives
import California.Credits

namespace TaxLaw.CheckFederalCaliforniaWork
open Lean StatutoryCheck

/-- Worksheet 1 for Form 540. The SSN and ITIN fields are eligibility
    facts. There are no taxpayer identifiers in the model. -/
structure Income where
  interestAndDividendsIncluding8814 : Nat
  netGain1040 : Int
  businessGain4797 : Int
  passiveNetIncome : Nat
  personalPropertyRental : Int
  relatedRentalExpenses : Nat
  deriving Repr, ToJson, FromJson

def investment (x : Income) :=
  x.interestAndDividendsIncluding8814 + x.passiveNetIncome +
    (x.netGain1040.toNat - x.businessGain4797.toNat) +
    (x.personalPropertyRental.toNat - x.relatedRentalExpenses)

inductive Filing where
  | unmarried
  | joint (ageOther : Nat)
  | marriedNotJoint (apartLastSixMonths separatedUnderLaw apartAtEnd : Bool)
  deriving Repr, ToJson, FromJson

inductive Relation where
  | sonOrDaughter | stepchild | eligibleFoster | siblingIncludingHalfOrStep | descendantOfListed | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Child where
  relation : Relation
  age : Nat
  validSSNorITIN : Bool
  daysWithFilerInCalifornia : Nat
  bornAliveAndDiedIn2025WithProof : Bool := false
  bornAfterOlderFilerSameYear : Bool := false
  permanentlyTotallyDisabled : Bool := false
  fullTimeStudent : Bool := false
  jointFiledOtherThanRefundOnly : Bool := false
  disqualifiedByMarriageOrPriority : Bool := false
  deriving Repr, ToJson, FromJson

def counts (age : Nat) (d : Child) :=
  d.relation != .other &&
    (d.validSSNorITIN || (d.age == 0 && d.bornAliveAndDiedIn2025WithProof)) &&
    183 ≤ d.daysWithFilerInCalifornia &&
    d.daysWithFilerInCalifornia ≤ 365 && !d.jointFiledOtherThanRefundOnly &&
    !d.disqualifiedByMarriageOrPriority && (d.permanentlyTotallyDisabled ||
      ((d.age < age || (d.age == age && d.bornAfterOlderFilerSameYear)) &&
        (d.age < 19 || (d.age < 24 && d.fullTimeStudent))))

def Qualified (age : Nat) (d : Child) : Prop :=
  d.relation ≠ .other ∧
    (d.validSSNorITIN ∨ (d.age = 0 ∧ d.bornAliveAndDiedIn2025WithProof)) ∧
    2 * d.daysWithFilerInCalifornia > 365 ∧ d.daysWithFilerInCalifornia ≤ 365 ∧
    ¬d.jointFiledOtherThanRefundOnly ∧ ¬d.disqualifiedByMarriageOrPriority ∧
    (d.permanentlyTotallyDisabled ∨
      ((d.age < age ∨ (d.age = age ∧ d.bornAfterOlderFilerSameYear)) ∧
       (d.age ≤ 18 ∨ (d.age ≤ 23 ∧ d.fullTimeStudent))))

theorem child_conditions (f : Nat) (d : Child) : counts f d = true ↔ Qualified f d := by
  simp [counts,Qualified,and_assoc]
  grind

structure Facts where
  status : Filing
  age : Nat
  validNumbersForBothIfJoint : Bool
  filed2555 : Bool
  nonresidentAlienDuringYear : Bool
  qualifyingChildOfAnother : Bool
  dependentOfAnother : Bool
  mainHomeCAPrincipalDays : Nat
  children : List Child
  federalAGI : Int
  earned : Int
  investmentItems : Income
  employeeCompensation : Nat
  netLossBeforeLimits : Nat
  remainingTax : Nat
  otherOutstandingAmounts : Nat
  deriving Repr, ToJson, FromJson

def older (x : Facts) := match x.status with
  | .joint n => max x.age n
  | _ => x.age

def Facts.qualifyingChildrenAges (x : Facts) :=
  (x.children.filter (counts (older x))).map Child.age

def route (x : Facts) : Bool :=
  let alone := !x.nonresidentAlienDuringYear && !x.qualifyingChildOfAnother
  match x.status with
  | .joint _ => true
  | .unmarried => alone && (!x.qualifyingChildrenAges.isEmpty || !x.dependentOfAnother)
  | .marriedNotJoint six legal separate =>
    alone && !x.qualifyingChildrenAges.isEmpty && (six || (legal && separate))

def passes (x : Facts) :=
  route x && x.validNumbersForBothIfJoint && !x.filed2555 &&
    x.federalAGI ≤ 32900 && investment x.investmentItems ≤ 4814 &&
    (!x.qualifyingChildrenAges.isEmpty || (older x ≥ 18 && x.mainHomeCAPrincipalDays ≥ 183))

def FilingRoute (x : Facts) : Prop :=
  match x.status with
  | .joint _ => True
  | .unmarried => ¬x.nonresidentAlienDuringYear ∧ ¬x.qualifyingChildOfAnother ∧
      (x.qualifyingChildrenAges = [] → ¬x.dependentOfAnother)
  | .marriedNotJoint six legal separate =>
      ¬x.nonresidentAlienDuringYear ∧ ¬x.qualifyingChildOfAnother ∧
      x.qualifyingChildrenAges ≠ [] ∧ (six ∨ (legal ∧ separate))

def Eligible (x : Facts) : Prop :=
  FilingRoute x ∧ x.validNumbersForBothIfJoint ∧ ¬x.filed2555 ∧
  x.federalAGI < 32901 ∧ investment x.investmentItems < 4815 ∧
  (x.qualifyingChildrenAges = [] → 18 ≤ older x ∧ 182 < x.mainHomeCAPrincipalDays)

theorem filing_tests (x : Facts) : passes x = true ↔ Eligible x := by
  have f : route x = true ↔ FilingRoute x := by
    cases s : x.status <;> simp [route,FilingRoute,s] <;> grind
  simp [Eligible,passes, f]
  grind

structure Award where
  calEITC : Nat
  youngChild : Nat
  offsetsNetTax : Nat
  offsetsOtherBalances : Nat
  refund : Nat
  deriving Repr, DecidableEq, ToJson

def initial (x : Facts) :=
  (California.calEITC x.earned x.federalAGI x.qualifyingChildrenAges.length).toNat

def qualifiesYoung (x : Facts) :=
  x.qualifyingChildrenAges.any (· < 6) && (initial x > 0 ||
    (x.earned ≤ 0 && x.employeeCompensation ≤ 35640 && x.netLossBeforeLimits ≤ 35640))

def award (x : Facts) : Award :=
  let e := initial x
  let y := if qualifiesYoung x then (California.youthCredit x.earned 1).toNat else 0
  let total := e + y
  let excess := total - x.remainingTax
  ⟨e,y,min x.remainingTax total,min excess x.otherOutstandingAmounts, excess - x.otherOutstandingAmounts⟩

def worksheet (x : Facts) : Nat :=
  let n := x.qualifyingChildrenAges.length
  let floor := if n = 0 then 4661 else if n = 1 then 6998 else 9823
  let a := California.earnedTable x.earned n
  let b := California.earnedTable x.federalAGI n
  (if x.federalAGI ≥ floor then min a b else a).toNat

def Young (x : Facts) : Prop :=
  (∃ age ∈ x.qualifyingChildrenAges, age < 6) ∧
  (0 < worksheet x ∨ (x.earned ≤ 0 ∧ x.employeeCompensation ≤ 35640 ∧ x.netLossBeforeLimits ≤ 35640))

/-- FTB 3514 lines 24–28. Truncate the reduction in cents before
    rounding the remaining credit. Any positive fractional dollar gets $1. -/
def line28 (earnings : Int) : Nat :=
  if earnings ≤ 27425 then 1189 else if earnings ≥ 32901 then 0
  else max 1 ((118950 - (earnings - 27425) * 2171 / 100) / 100).toNat

theorem graduated_amount (n : Int) : (California.youthCredit n 1).toNat = line28 n := by
  simp [California.youthCredit, California.nearest, California.pos, line28]
  repeat' split
  all_goals omega

def Payment (x : Facts) (v : Award) : Prop :=
  v.calEITC = worksheet x ∧
  ((Young x ∧ v.youngChild = line28 x.earned) ∨
   (¬Young x ∧ v.youngChild = 0)) ∧
  v.offsetsNetTax + v.offsetsOtherBalances + v.refund = v.calEITC + v.youngChild ∧
  v.offsetsNetTax ≤ x.remainingTax ∧ v.offsetsOtherBalances ≤ x.otherOutstandingAmounts ∧
  (0 < v.offsetsOtherBalances + v.refund → v.offsetsNetTax = x.remainingTax) ∧
  (0 < v.refund → v.offsetsOtherBalances = x.otherOutstandingAmounts)

theorem worksheet_amount (x : Facts) : initial x = worksheet x := by
  unfold initial worksheet California.calEITC
  by_cases h : x.earned = x.federalAGI <;> simp [h]
  grind

theorem amount_fields (x : Facts) (v : Award) : award x = v ↔ Payment x v := by
  have h : qualifiesYoung x = true ↔ Young x := by
    simp [qualifiesYoung, Young, worksheet_amount, and_assoc]
  cases v
  by_cases t : qualifiesYoung x <;>
    simp [award, Payment, ← h, t, worksheet_amount, graduated_amount] <;> omega

def compute (x : Facts) : Outcome Award :=
  if passes x then .ordinary (award x) else .outside

theorem entitlement_agrees (x : Facts) (y : Outcome Award) :
    compute x = y ↔ (Eligible x ∧ ∃ v, Payment x v ∧ y = .ordinary v) ∨
      (¬Eligible x ∧ y = .outside) := by
  by_cases h : passes x <;> simp [compute, ← filing_tests, ← amount_fields, h, eq_comm]

def daughter (n : Nat) : Child :=
  { relation := .sonOrDaughter, age := n, validSSNorITIN := true, daysWithFilerInCalifornia := 365 }

theorem age_and_qualifying_residence :
    counts 23 {daughter 23 with fullTimeStudent := true} = false ∧
    counts 23 {daughter 23 with permanentlyTotallyDisabled := true,
                                daysWithFilerInCalifornia := 183} = true ∧
    counts 23 {daughter 4 with daysWithFilerInCalifornia := 182} = false :=
  by decide +kernel

def exampleHousehold : Facts :=
  ⟨.unmarried,30,true,false,false,false,false,365,[daughter 5],7000,7000,⟨4814,0,0,0,0,0⟩,7000,0,0,200⟩
def noEarnings := {exampleHousehold with earned := 0, federalAGI := 0, employeeCompensation := 0}
def work := rule _ compute entitlement_agrees exampleHousehold
def child := rule _ compute entitlement_agrees noEarnings

set_option maxRecDepth 100000 in
theorem investment_limit_and_credit :
    compute exampleHousehold = .ordinary ⟨2016,1189,0,200,3005⟩ ∧
    compute {exampleHousehold with investmentItems.passiveNetIncome := 1} = .outside :=
  by decide +kernel

set_option maxRecDepth 100000 in
theorem newborn_documentation :
    let childFact := {daughter 0 with validSSNorITIN := false, bornAliveAndDiedIn2025WithProof := true}
    compute {exampleHousehold with children := [childFact]} = .ordinary ⟨2016,1189,0,200,3005⟩ ∧
    counts 30 {childFact with bornAliveAndDiedIn2025WithProof := false} = false ∧
    counts 30 {childFact with age := 1} = false :=
  by decide +kernel

theorem zero_wages_and_sixth_birthday :
    compute noEarnings = .ordinary ⟨0,1189,0,200,989⟩ ∧
    compute {noEarnings with children := [daughter 6]} = .ordinary ⟨0,0,0,0,0⟩ ∧
    compute {noEarnings with netLossBeforeLimits := 35641} = .ordinary ⟨0,0,0,0,0⟩ :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaWork
