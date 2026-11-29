import TaxLaw.Options
import California.Combined

namespace TaxLaw
open California.Date TaxCode.Individual Lean
abbrev Date := California.Date

namespace Educator

/-- Eligible job in a qualifying K–12 school, ordinary qualified costs,
    and reimbursements or tax-free assistance must be established. -/
structure Teacher where
  eligibleJob : Bool
  hoursInSchoolYear : Nat
  expenses : Nat
  reimbursedOrTaxFree : Nat
  deriving Repr, ToJson, FromJson

def allowed (t : Teacher) :=
  if t.eligibleJob && t.hoursInSchoolYear ≥ 900 then
    min 300 (t.expenses - t.reimbursedOrTaxFree) else 0

theorem per_person (t : Teacher) :
    allowed t ≤ 300 ∧ allowed t ≤ t.expenses - t.reimbursedOrTaxFree ∧
    (t.hoursInSchoolYear < 900 ∨ t.eligibleJob = false → allowed t = 0) := by
  unfold allowed; grind

structure Pair where
  head : Teacher
  spouse : Option Teacher
  deriving Repr, ToJson, FromJson

def amount (t : Pair) : Nat := allowed t.head + (t.spouse.map allowed).getD 0

def enter (h : Household) (t : Option Pair) : Except String Household := do
  match t with
  | none =>
    if h.filing == .mfj && h.educatorExpenses > 300 then
      throw "Split joint educator expenses by person above $300."
    return h
  | some p =>
    if h.educatorExpenses ≠ 0 || (p.spouse.isSome && (h.filing != .mfj || h.spouse.isNone)) then
      throw "Use one educator entry. A second claim requires a joint return."
    return {h with educatorExpenses := amount p}

theorem no_pooling (a b : Teacher) (full : 300 ≤ a.expenses - a.reimbursedOrTaxFree)
    (first : a.eligibleJob && a.hoursInSchoolYear ≥ 900) :
    amount ⟨a,some b⟩ = 300 + allowed b := by
  simp only [amount, Option.map_some, Option.getD_some, allowed, first, ↓reduceIte]
  omega

theorem added_back (h : Household) (a : California.Adjustments) (agi ss : Int) :
    California.stateAGI h a (agi - A.educatorDeduction h) ss =
      California.stateAGI {h with educatorExpenses := 0} a agi ss := by
  unfold California.stateAGI A.hsaDeduction A.educatorDeduction
  dsimp only; omega

end Educator

namespace Mortgage
/-! Pub. 936 Table 1. Debts secured by qualified residences, traced to
    acquiring/building/improving them, at reviewed average balances. Original
    dates for qualified refinancings must be split from cash-outs upstream. -/
structure Contract where
  entered : Date
  closeBy : Date
  purchased : Date
  writtenBindingPrincipalResidence : Bool
  deriving Repr, ToJson, FromJson

def protectedPurchase (c : Contract) : Bool :=
  c.writtenBindingPrincipalResidence && c.entered.stamp < 20171215 &&
    c.closeBy.stamp < 20180101 && c.purchased.stamp < 20180401

theorem contract_dates (c : Contract) :
    protectedPurchase c = true ↔ c.writtenBindingPrincipalResidence = true ∧
    c.entered.stamp < 20171215 ∧ c.closeBy.stamp < 20180101 ∧ c.purchased.stamp < 20180401 := by
  simp [protectedPurchase, and_assoc]

structure Loan where
  incurred : Date
  binding : Option Contract
  balance : Nat
  deriving Repr, ToJson, FromJson

structure Debts where
  grandfathered : Nat := 0
  old : Nat := 0
  recent : Nat := 0
  deriving Repr, ToJson

def addLoan (s : Debts) (l : Loan) : Debts :=
  if l.incurred.stamp ≤ 19871013 then {s with grandfathered := s.grandfathered + l.balance}
  else if l.incurred.stamp ≤ 20171215 ||
      (l.incurred.stamp ≤ 20180401 && l.binding.any protectedPurchase) then
    {s with old := s.old + l.balance}
  else {s with recent := s.recent + l.balance}

def total (s : Debts) := s.grandfathered + s.old + s.recent
def oldCap (separate : Bool) := if separate then 500000 else 1000000
def newCap (separate : Bool) := if separate then 375000 else 750000

def federal (d : Debts) (sep : Bool) :=
  let l6 := min (max d.grandfathered (oldCap sep)) (d.grandfathered + d.old)
  min (max l6 (newCap sep)) (l6 + d.recent)

def stateAcquisition (d : Debts) (sep : Bool) :=
  min (total d) (max d.grandfathered (oldCap sep))

theorem cap_order (d : Debts) (s : Bool) :
    d.grandfathered ≤ federal d s ∧ federal d s ≤ stateAcquisition d s ∧
    stateAcquisition d s ≤ total d := by
  cases s <;> simp [federal, stateAcquisition, total, oldCap, newCap] <;> omega

def allowed (interest loan eligible : Nat) :=
  if eligible ≥ loan then interest else
    (interest * ((1000*eligible + loan/2)/loan) + 500) / 1000

theorem all_interest (i d k : Nat) (h : d ≤ k) : allowed i d k = i := by simp [allowed, h]

structure Debtor where
  loans : List Loan
  /-- Portion of excess acquisition debt separately established eligible for
      California home equity debt (including equity/FMVs). No personal-use loan. -/
  equityEligibleExcess : Nat
  deriving Repr, ToJson, FromJson

structure Interest where
  debts : Debts
  federal : Nat
  california : Nat
  deriving Repr, ToJson

def calculate (r : Debtor) (sep : Bool) (interest : Nat) : Except String Interest := do
  for l in r.loans do
    if !l.incurred.valid || l.incurred.year > 2025 then throw "Invalid mortgage date"
    if let some c := l.binding then
      if ![c.entered,c.closeBy,c.purchased].all California.Date.valid ||
          c.entered.stamp > c.closeBy.stamp || c.entered.stamp > c.purchased.stamp then
        throw "Review binding contract and actual closing"
  let d := r.loans.foldl addLoan {}
  let state := stateAcquisition d sep
  if total d = 0 || r.equityEligibleExcess > total d - state ||
      r.equityEligibleExcess > (if sep then 50000 else 100000) then
    throw "Review debt balances and California home-equity capacity"
  return ⟨d, allowed interest (total d) (federal d sep),
             allowed interest (total d) (state+r.equityEligibleExcess)⟩
end Mortgage

namespace Early
/-! §72(t), RTC §17085, ordinary fully taxable distribution already in
    Form 1040 lines 4b/5b. One account of the primary filer, no conversions,
    recapture, public safety class, disaster rules or additional exceptions. -/
inductive Account where
  | ira | simple (first : Date) | employeePlan
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Relief where
  | ordinary | death | disabled72m7 | irsLevy | ftbNotice
  | qualifiedPeriodic (separated : Bool)
  | separated (on : Date)
  | domesticRelationsOrder (alternatePayee : Bool)
  | qualifiedEducation (expenses : Nat)
  | qualifiedMedical (allowable213RegardlessOfItemizing : Nat)
  | publicSafety (qualifiedClassAndPlan : Bool) (separated : Date) (yearsOfService : Nat)
  | coverage (weeksConsecutiveBySeparation yearCompensation reemployedDays premiums213 : Nat)
  | birthOrAdoption (eligibleChildPlanAndTIN : Bool) (event : Date) (alreadyUsed : Nat)
  | terminal (certified : Date) (prognosisMonths : Nat)
  | emergency (qualifiedPlanAndNeeds : Bool) (firstThisYear : Bool)
      (vested : Nat) (priorUnrepaidWithinThreeYears subsequentContributions : Nat)
  | firstHome (meetsOwnershipTest : Bool) (usedOn : Date) (cost priorUsed : Nat)
  deriving Repr, ToJson, FromJson

structure Withdrawal where
  account : Account
  birth : Date
  paid : Date
  included : Nat
  caBasisRemaining : Nat
  exception : Relief
  deriving Repr, ToJson, FromJson

def underAge (x : Withdrawal) := x.paid.stamp < (ISO.afterMonths x.birth 714).stamp
instance (x : Withdrawal) : Decidable (underAge x) := inferInstanceAs (Decidable (_ < _))

def firstTwo (x : Withdrawal) : Bool :=
  match x.account with
  | .simple first => decide (x.paid.stamp < (ISO.afterMonths first 24).stamp)
  | _ => false

def exempt (x : Withdrawal) : Nat :=
  if ¬ underAge x then x.included else
  let plan := x.account == .employeePlan
  match x.exception with
  | .ordinary | .ftbNotice => 0
  | .death | .disabled72m7 | .irsLevy => x.included
  | .qualifiedPeriodic separated => if !plan || separated then x.included else 0
  | .separated d => if plan && d.year ≥ x.birth.year + 55 && d.stamp ≤ x.paid.stamp then x.included else 0
  | .domesticRelationsOrder alternate => if plan && alternate then x.included else 0
  | .qualifiedEducation cost => if plan then 0 else min x.included cost
  | .qualifiedMedical cost => min x.included cost
  | .publicSafety ok day years =>
    if plan && day.stamp ≤ x.paid.stamp &&
      (day.year ≥ x.birth.year + 55 || (ok && (day.year ≥ x.birth.year + 50 || years ≥ 25)))
    then x.included else 0
  | .coverage weeks year days cost =>
    if !plan && weeks ≥ 12 && days < 60 && year ≤ x.paid.year && x.paid.year ≤ year+1
    then min x.included cost else 0
  | .birthOrAdoption ok day used =>
    if ok && day.stamp ≤ x.paid.stamp && x.paid.stamp < (ISO.afterMonths day 12).stamp
    then min x.included (5000-used) else 0
  | .terminal day months => if day.stamp ≤ x.paid.stamp && months ≤ 84 then x.included else 0
  | .emergency ok first vested unrepaid additions =>
    if ok && first && unrepaid ≤ additions
    then min x.included (min 1000 (vested-1000)) else 0
  | .firstHome test day cost prior =>
    if !plan && test && day.stamp ≥ x.paid.stamp && day.stamp ≤ (California.Statute.plusDays 120 x.paid).stamp
    then min x.included (min cost (10000-prior)) else 0

structure Tax where
  exempt : Nat
  federalBase : Nat
  caExcludedBasis : Nat
  caBase : Nat
  federalTax : Nat
  stateEarly : California.Early
  deriving ToJson, Repr

def stateWaiver (x : Withdrawal) : Bool :=
  match x.exception with
  | .ftbNotice => decide (x.paid.year ≥ 2000)
  | _ => false

def assess (x : Withdrawal) : Tax :=
  let e := exempt x
  let us := x.included - e
  let basis := min x.included x.caBasisRemaining
  let ca := if stateWaiver x then 0 else x.included - basis - e
  let simple := firstTwo x
  ⟨e, us, basis, ca, (us * (if simple then 25 else 10) + 50)/100,
   if simple then {simpleFirstTwoYears := ca} else {retirement := ca}⟩

theorem retirement_age (x : Withdrawal) (h : ¬ underAge x) :
    (assess x).federalTax = 0 ∧ (assess x).caBase = 0 := by
  simp [assess, exempt, h]

theorem state_basis (x : Withdrawal) :
    (assess x).caBase ≤ (assess x).federalBase ∧
    (assess x).caExcludedBasis + (x.included - x.caBasisRemaining) = x.included := by
  simp only [assess]; split <;> omega

theorem simple_rates (x : Withdrawal) (simple : firstTwo x = true) :
    let t := assess x
    t.federalTax = (t.federalBase * 25 + 50)/100 ∧
      California.distributionTaxes t.stateEarly = (6*(t.caBase : Int) + 50)/100 := by
  simp [assess, simple, California.distributionTaxes, California.portion, California.nearest]; omega

def calculate (h : Household) (x : Withdrawal) : Except String Tax := do
  if !x.birth.valid || !x.paid.valid2025 || x.birth.stamp > x.paid.stamp ||
      !(ISO.afterMonths x.birth 714).valid ||
      x.included > (if x.account == .employeePlan then h.pensions else h.iraDistributions) then
    throw "Review reported taxable distribution, birthdays and applicable account"
  if let .simple d := x.account then
    if !d.valid || !(ISO.afterMonths d 24).valid || d.stamp > x.paid.stamp then
      throw "Review SIMPLE IRA opening date"
  match x.exception with
  | .separated d | .publicSafety _ d _ | .terminal d _ => if !d.valid || d.stamp < x.birth.stamp then throw "Review separation date"
  | .birthOrAdoption _ d u =>
    if !d.valid || !(ISO.afterMonths d 12).valid || u > 5000 then throw "Review birth or adoption"
  | .firstHome _ d _ u => if !d.valid || u > 10000 then throw "Review first home distribution"
  | _ => pure ()
  return assess x
end Early

namespace Family
/-! 8615 / 3800, ordinary income family computation. Parent and siblings'
    income and tax inputs already determined. §59(j) is suspended federally. -/
structure Child where
  parentAlive : Bool
  requiredToFile : Bool
  fullTimeStudent : Bool
  support : Nat
  earned : Nat
  us : California.ChildTax
  deriving Repr, ToJson, FromJson

def ageSupport (age earned support : Nat) (student : Bool) : Bool :=
  age < 18 || ((age == 18 || (age < 24 && student)) && 2*earned ≤ support)

theorem support_boundary (age earned support : Nat) (student : Bool)
    (a : 18 ≤ age) (b : age = 18 ∨ (age < 24 ∧ student = true)) :
    ageSupport age earned support student = true ↔ 2*earned ≤ support := by
  simp [ageSupport, b, Nat.not_lt.mpr a]

def subject (r : Child) (h : Household) : Bool :=
  r.parentAlive && r.requiredToFile && h.filing != .mfj &&
    ageSupport h.head.age r.earned r.support r.fullTimeStudent && r.us.unearned > 2700

def childTax (c : California.ChildTax) (f : Filing) (ti : Int) (it : Bool) :=
  let floor := if it then max 2700 (1350 + c.connectedDeductions) else 2700
  let own := min (Int.ofNat (c.unearned - floor)) ti
  let family := own + c.siblingsNetUnearned
  let excess := max 0 (C.line16Tax c.parentFiling (c.parentTaxable + family) - c.parentTaxWithout3803)
  let childPart := if family ≤ 0 then 0 else roundDollar (excess * own) family
  max (C.line16Tax f ti) (C.line16Tax f (ti-own) + childPart)

theorem ordinary_floor (c : California.ChildTax) (f : Filing) (ti : Int) (it : Bool) :
    C.line16Tax f ti ≤ childTax c f ti it := by simp only [childTax]; omega

structure InterestOnly where
  age : Nat
  student : Bool
  taxableInterest : Nat
  requiredToFile : Bool
  jointReturn : Bool
  estimatedPaymentsOrWithholding : Bool
  properElectingParent : Bool
  deriving Repr, ToJson, FromJson

def electable (c : InterestOnly) : Bool :=
  (c.age < 19 || (c.age < 24 && c.student)) && c.requiredToFile && !c.jointReturn &&
  !c.estimatedPaymentsOrWithholding && c.properElectingParent &&
  c.taxableInterest > 1350 && c.taxableInterest < 13500

def income (c : InterestOnly) := c.taxableInterest - 2700

def addition (c : InterestOnly) := (min 1350 (c.taxableInterest - 1350) + 5)/10

theorem election_bounds (c : InterestOnly) :
    addition c ≤ 135 ∧ (c.taxableInterest ≥ 13500 → electable c = false) := by
  constructor
  · unfold addition; omega
  · intro h; simp [electable, Nat.not_lt.mpr h]

end Family
end TaxLaw
