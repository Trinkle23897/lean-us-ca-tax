import California.EarnedTable
import Lean.Data.Json

/-! 2025 FTB 3514, 3506, Schedule S and the Form 540 credit worksheets.
    Claim inputs denote facts satisfying the non-monetary tests indicated below. -/
namespace California
open TaxCode.Individual Lean

def narrow (f : Filing) := f == .single || f == .mfs

/-- FTB 3514 step 3. Disabled denotes permanent and total disability.
    The older spouse's age is used only for a joint return. The relationship,
    residence, joint-return and tie-breaker tests are separate. -/
-- RTC 17052
def qualifyingAge (child : Dependent) (olderFilerAge : Nat) : Bool :=
  child.disabled || (child.age < olderFilerAge &&
    (child.age < 19 || (child.student && child.age < 24)))

theorem no_age_exception_for_student (d : Dependent) (age : Nat)
    (notDisabled : d.disabled = false) (older : age ≤ d.age) :
    qualifyingAge d age = false := by
  simp [qualifyingAge, notDisabled, show ¬ d.age < age by omega]

/-- FTB 3514 steps 1–5. The caller determines qualifying children (including
    ties), eligible IDs, filing, separation, residency, other dependency, and
    whether the zero-earnings special rule may be used. Days are for the
    shorter qualifying stay if a joint return. Amounts use the 3514 worksheets. -/
structure EarnedClaim where
  earned : Int
  investments : Nat
  daysInCalifornia : Nat
  qualifyingChildren : Nat
  childUnderSix : Bool := false
  eligibleHeadFosterHistory : Bool := false
  eligibleSpouseFosterHistory : Bool := false
  compensation : Nat := 0
  netLossBeforeLimits : Nat := 0
  deriving FromJson, ToJson, Repr

structure Refundables where
  eitc : Int := 0
  young : Int := 0
  foster : Int := 0
  deriving ToJson, Repr, DecidableEq

def earnedTable (income : Int) (children : Nat) : Int :=
  if h : 1 ≤ income ∧ income ≤ 32900 then
    let i := ((income-1)/50).toNat
    have hi : i < earnedRows.size := by rw [earnedRows_size]; dsimp [i]; omega
    let (a, b, c, d) := earnedRows[i]
    match children with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d
  else 0

/-- Each row is constant on its 50-dollar closed interval. This lets a
    check of one amount per column verify the entire published lookup. -/
theorem earned_interval (row : Nat) (hr : row < 658) (n : Nat) (i : Int)
    (lo : 50 * (row : Int) < i) (hi : i ≤ 50 * (row : Int) + 50) :
    earnedTable i n = earnedTable (50 * (row : Int) + 1) n := by
  have h : 1 ≤ i ∧ i ≤ 32900 := by omega
  have k : 1 ≤ 50 * (row : Int) + 1 ∧ 50 * (row : Int) + 1 ≤ 32900 := by omega
  have a : ((i - 1) / 50).toNat = row := by omega
  have b : ((50 * (row : Int) + 1 - 1) / 50).toNat = row := by omega
  simp only [earnedTable, dif_pos h, dif_pos k, a, b]

-- RTC 17052
def calEITC (earned federalAGI : Int) (children : Nat) :=
  let peak := if children = 0 then 4661 else if children = 1 then 6998 else 9823
  let primary := earnedTable earned children
  if earned = federalAGI ∨ federalAGI < peak then primary
  else min primary (earnedTable federalAGI children)

set_option maxRecDepth 100000 in
/-- Two public x3000 test cases. Both have one dependent student older
    than the taxpayer. Compare one and two qualifying children. -/
theorem age_test_effect :
    qualifyingAge {age := 23, student := true} 20 = false ∧
    qualifyingAge {age := 22, student := true} 19 = false ∧
    (calEITC 9773 9773 1, calEITC 9773 9773 2) = (1220, 3324) ∧
    (calEITC 15213 17628 1, calEITC 15213 17628 2) = (459, 687) := by decide +kernel

/-- Lines 25–28 and 36–39. Truncate the reduction at cents, then round the
    credit. One positive sub-dollar credit is reported as one dollar. -/
-- RTC 17052.1 17052.2
def youthCredit (earned : Int) (units : Nat) : Int :=
  let cents := 118900 * units - (pos (earned - 27425) * (2171 * units)) / 100
  if earned > 32900 ∨ cents ≤ 0 then 0 else max 1 (nearest cents 100)

def fosterUnit (historyOK : Bool) (age : Nat) : Nat :=
  if historyOK && 18 ≤ age && age < 26 then 1 else 0

-- RTC 17052 17052.1 17052.2
def refundables (h : Household) (agi : Int) (c : EarnedClaim) (proration : Int) : Refundables :=
  let spouseAge := (h.spouse.map Person.age).getD 0
  if c.daysInCalifornia < 183 || c.investments > 4814 || agi > 32900 ||
      (c.qualifyingChildren == 0 && max h.head.age spouseAge < 18) then {}
  else
    let earned := calEITC c.earned agi c.qualifyingChildren
    let zeroException := c.earned ≤ 0 && c.compensation ≤ 35640 && c.netLossBeforeLimits ≤ 35640
    let young := c.childUnderSix && c.qualifyingChildren > 0 && (earned > 0 || zeroException)
    let fosters := fosterUnit c.eligibleHeadFosterHistory h.head.age +
      fosterUnit c.eligibleSpouseFosterHistory spouseAge
    { eitc := portion earned proration,
      young := if young then portion (youthCredit c.earned 1) proration else 0,
      foster := if earned > 0 then portion (youthCredit c.earned fosters) proration else 0 }

theorem investment_cutoff (h : Household) (agi p : Int) (c : EarnedClaim)
    (over : 4814 < c.investments) : refundables h agi c p = {} := by
  simp [refundables, over]

theorem youth_phaseout (x : Int) (n : Nat) (h : 32901 ≤ x) : youthCredit x n = 0 := by
  simp [youthCredit, show x > 32900 by omega]

/-- These are 3506 California expenses after excluded benefits. Both earnings
    amounts include deemed monthly income where appropriate. -/
structure Care where
  persons : Nat
  expenses : Nat
  ownEarnings : Nat
  jointSpouseEarnings : Nat
  excludedBenefits : Nat := 0
  priorYearCredit : Nat := 0
  deriving FromJson, ToJson, Repr

-- RTC 17052.6
def careCredit (c : Care) (filing : Filing) (agi : Int) : Int :=
  if agi > 100000 then 0 else
  let spouse := if filing == .mfj then c.jointSpouseEarnings else c.ownEarnings
  let cap := 3000 * min c.persons 2 - c.excludedBenefits
  let base := min (min cap c.expenses) (min c.ownEarnings spouse)
  let rate := max 20 (35 - (pos (agi - 15000) + 1999)/2000)
  let ca := if agi ≤ 40000 then 50 else if agi ≤ 70000 then 43 else 34
  percent (percent base rate) ca + c.priorYearCredit

inductive Rent where
  | noClaim | ordinary | jointHalf | separateFull
  deriving FromJson, ToJson, Repr, DecidableEq

-- RTC 17053.5
def renter (f : Filing) (worldAGI : Int) (r : Rent) : Int :=
  if worldAGI > (if narrow f then 53994 else 107988) then 0 else
  match r with
  | .noClaim => 0
  | .ordinary => if narrow f then 60 else 120
  | .jointHalf => if f == .mfj then 60 else 0
  | .separateFull => if f == .mfs then 120 else 0

inductive FamilyCredit where
  | noClaim | jointCustody | dependentParent
  deriving FromJson, ToJson, Repr, DecidableEq

-- RTC 17054.5
def familyCredit (f : Filing) (base : Int) (claim : FamilyCredit) : Int :=
  let ok : Bool := match claim with
    | .noClaim => false
    | .jointCustody => narrow f
    | .dependentParent => f == .mfs
  if ok then min 610 (percent (pos base) 30) else 0

-- RTC 17054.7
def seniorHead (age : Nat) (agi taxable : Int) (historyOK : Bool) : Int :=
  if historyOK && age ≥ 65 && agi ≤ 98652 then min 1860 (percent taxable 2) else 0

-- RTC 17052.25
def adoption (costPerChild : List Nat) : Int :=
  (costPerChild.map fun (c : Nat) => min 2500 (percent c 50)).sum

structure OtherState where
  doubleTaxedHere : Nat
  doubleTaxedThere : Nat
  otherAGI : Nat
  taxPaidThere : Nat
  deriving FromJson, ToJson, Repr

/-- One jurisdiction already tested for reciprocity, residency and sourcing. -/
-- RTC 18001 18002
def otherStateCredit (o : OtherState) (caTax caAGI : Int) :=
  min (portion caTax (share o.doubleTaxedHere caAGI))
      (portion o.taxPaidThere (share o.doubleTaxedThere o.otherAGI))

/-- Schedule P section A credits cannot reach below tentative minimum tax.
    Inputs use line 35 (or 540NR line 42) and already qualified credits. -/
-- RTC 17039 17063
def aboveMinimum (afterExemptions tmt available : Int) :=
  min (pos (afterExemptions - tmt)) (pos available)

theorem credit_floor (regular tmt available : Int) :
    min regular tmt ≤ regular - aboveMinimum regular tmt available := by
  unfold aboveMinimum pos; omega

end California
