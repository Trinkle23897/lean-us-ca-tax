import TaxLaw.CorporateUS

/-! IRC §163(j) and §448(c), calendar year 2025. The common multiplier
    in Corp.scale compares annualized receipts exactly, even for short
    years. Gross receipts are group totals net of internal transactions
    after §§52(a),(b),414(m),(o), including predecessors. -/
namespace TaxLaw.Interest
open Lean

structure Receipts where
  months : Nat
  gross : Nat
  returnsAndAllowances : Nat := 0
  deriving Repr, ToJson, FromJson

def annual (r : Receipts) := Corp.scale r.months * (r.gross-r.returnsAndAllowances)
def small (previous : List Receipts) :=
  decide ((previous.map annual).sum ≤ 31000000*27720*previous.length)

theorem short_year (r : Receipts) (lo : 0 < r.months) (hi : r.months ≤ 12) :
    annual r * r.months = (r.gross-r.returnsAndAllowances)*(27720*12) := by
  rw [annual,Nat.mul_comm (Corp.scale r.months),Nat.mul_assoc,Corp.exact_annualization r.months lo hi]

theorem gross_boundary (a b c : Nat) :
    small [⟨12,a,0⟩,⟨12,b,0⟩,⟨12,c,0⟩] = true ↔ a+b+c ≤ 93000000 := by
  unfold small
  rw [decide_eq_true_eq]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,annual,Nat.sub_zero,
    List.length_cons,List.length_nil,Nat.add_zero, ← Nat.add_assoc, ← Nat.mul_add]
  change 27720*(a+b+c) ≤ 27720*93000000 ↔ _
  exact Nat.mul_le_mul_left_iff (by decide)

-- §448(b) exceptions for farms and service corporations do not
-- displace the separate tax-shelter prohibition.
def cashProhibited (shelter cCorporate farm qualifiedService passes : Bool) :=
  shelter || (cCorporate && !farm && !qualifiedService && !passes)

def shelter (listed461i3 after461i4 onlySNotice allMustNotify : Bool) :=
  listed461i3 && after461i4 && !(onlySNotice && allMustNotify)

def groupStock (parentElects : Bool) (sameFieldBps : Nat) :=
  parentElects && 9000 ≤ sameFieldBps

def uncollectible (serviceField passedEveryPriorYear chargesInterest latePenalty : Bool)
    (owed estimate : Nat) :=
  if (serviceField || passedEveryPriorYear) && !chargesInterest && !latePenalty
    then min owed estimate else 0

theorem no_cash_relief (c f s p : Bool) (claimed amount : Nat) :
    cashProhibited true c f s p = true ∧
    uncollectible s p true c amount claimed = 0 ∧
    uncollectible s p c true amount claimed = 0 := by
  simp [cashProhibited,uncollectible]

inductive Activity where
  | normal | employee
  | real469c7 (irrevocablyElected : Bool)
  | farm263AOrCooperative (irrevocablyElected : Bool)
  | listedUtility (qualifyingRateApproval : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson

def excepted : Activity → Bool
  | .normal => false
  | .employee => true
  | .real469c7 b | .farm263AOrCooperative b | .listedUtility b => b

inductive Vehicle where
  | road | boat | farmEquipment | camper (temporaryLiving towOrAffix : Bool) | other
  deriving Repr, ToJson, FromJson

def floorCredit (v : Vehicle) (forSaleOrLease securedByInventory : Bool) (paid : Nat) :=
  let ok := match v with
    | .camper temporary tow => temporary && tow
    | .other => false
    | _ => true
  if ok && forSaleOrLease && securedByInventory then paid else 0

theorem new_camper (temp tow inventory collateral : Bool) (paid : Nat) (has : 0 < paid) :
    floorCredit (.camper temp tow) inventory collateral paid = paid ↔
    temp = true ∧ tow = true ∧ inventory = true ∧ collateral = true := by
  simp [floorCredit,show ¬ 0 = paid by omega,and_assoc]

/-- Line 6 of Form 8990 assumes all otherwise allowed current interest
    but no prior carry. Add back current interest, remove floor-plan
    interest on line 20. Nonbusiness is signed net income. The exclusion
    for foreign inclusions first applies in 2026. -/
structure IncomeAdjustments where
  tentative : Int
  deductedCurrentInterest : Nat
  floorFinancingLine20 : Nat
  interestIncome : Nat
  nonbusinessNet : Int
  deductedNOL : Nat
  deducted199A : Nat
  depreciationAmortizationDepletion : Nat
  otherRegulatoryAdjustments : Int
  deriving Repr, ToJson, FromJson

def ati (p : IncomeAdjustments) :=
  p.tentative + p.deductedCurrentInterest - p.floorFinancingLine20 - p.interestIncome - p.nonbusinessNet +
    p.deductedNOL + p.deducted199A + p.depreciationAmortizationDepletion +
    p.otherRegulatoryAdjustments

def shareATI (i : Int) := (3*i.toNat+5)/10

theorem adjusted_2025 (p : IncomeAdjustments) (x : Nat) :
    ati {p with tentative := p.tentative-x,
                depreciationAmortizationDepletion := p.depreciationAmortizationDepletion+x} = ati p ∧
    (ati p ≤ 0 → shareATI (ati p) = 0) := by
  simp only [shareATI,ati]; omega

inductive Entity where
  | c | s | partnership | individual
  deriving DecidableEq, Repr, ToJson, FromJson

structure Business where
  entity : Entity
  groupHistoryFrom : Nat
  preceding : List Receipts
  taxShelter : Bool
  activity : Activity
  /-- Otherwise eligible after basis, timing, capitalization; before
      at-risk, passive and excess loss tests. Floor expense INCLUDED. -/
  current : Nat
  priorUS : Nat
  businessInterestIncome : Nat
  floorExpense : Nat
  adjustedTaxableIncome : Int
  deriving Repr, ToJson, FromJson

def businessValid (x : Business) :=
  2022 ≤ x.groupHistoryFrom && x.groupHistoryFrom ≤ 2024 &&
    x.groupHistoryFrom + x.preceding.length == 2025 &&
    x.preceding.all (fun p => 0 < p.months && p.months ≤ 12 && p.returnsAndAllowances ≤ p.gross) &&
    (x.entity != .partnership || x.priorUS == 0) && x.floorExpense ≤ x.current &&
    (!excepted x.activity || x.priorUS == 0)

def applies (x : Business) :=
  !excepted x.activity && (x.taxShelter || !small x.preceding)

def ceiling (x : Business) :=
  x.businessInterestIncome + shareATI x.adjustedTaxableIncome + x.floorExpense

structure BusinessAmounts where
  within163j : Bool
  computedCap : Nat
  federalAllowed : Nat
  federalForNextYear : Nat
  excessForPartners : Nat
  californiaCurrent : Nat
  deriving DecidableEq, Repr, ToJson

def carryAt (x : Business) (apply : Bool) : BusinessAmounts :=
  let eligible := x.current+x.priorUS
  let permitted := if apply then min eligible (ceiling x) else eligible
  let excess := eligible-permitted
  ⟨apply, ceiling x, permitted, if x.entity = .partnership then 0 else excess,
    if x.entity = .partnership then excess else 0, x.current⟩

def business (x : Business) := carryAt x (applies x)

def checkBusiness (x : Business) : Except String BusinessAmounts :=
  if businessValid x then .ok (business x)
  else .error "Review aggregated prior years, partnership carry, floor interest or changing excepted status"

theorem business_branches (x : Business) :
    (applies x = false → (business x).federalAllowed = x.current+x.priorUS) ∧
    (applies x = true → (business x).federalAllowed ≤ ceiling x) ∧
    (business x).californiaCurrent = x.current := by
  simp [business, carryAt]; grind

theorem retained_at_entity (x : Business) :
    let a := business x
    (x.entity = .partnership → a.federalForNextYear = 0) ∧
    (x.entity ≠ .partnership → a.excessForPartners = 0) ∧
    a.federalAllowed+a.federalForNextYear+a.excessForPartners = x.current+x.priorUS := by
  simp only [business,carryAt]
  split <;> split <;> simp_all <;> omega

/-- §163(j)(4)(C) excess taxable income before allocation and rounding.
    Numerator in tenths of a dollar avoids dividing by rounded zero.
    §1.163(j)-6 also permits same-partnership excess interest income. -/
def excessTaxable (i : Int) (out floor inc : Nat) :=
  (3*i.toNat - 10*(out-floor-inc)+1) / 3

def released (samePartnership : Bool) (old eti excessInterestIncome : Nat) :=
  if samePartnership then min old (eti + excessInterestIncome) else 0

def basisChange (before ebie releasedAlready : Nat) :=
  let reduced := min before ebie
  (before-reduced,reduced-releasedAlready)

theorem same_entity (a b c basis already : Nat) :
    released false a b c = 0 ∧ released true a b c ≤ a ∧
    (basisChange basis a already).1 + (basisChange basis a already).2 ≤ basis ∧
    (basisChange basis a 0).1 + (basisChange basis a 0).2 = basis := by
  simp [released,basisChange]; omega

def grossSample (extra : Nat) : Business :=
  {entity := .individual, groupHistoryFrom := 2022, taxShelter := false, activity := .normal,
   preceding := [⟨12,31000000,0⟩,⟨12,31000000,0⟩,⟨12,31000000+extra,0⟩],
   current := 75000, priorUS := 0, businessInterestIncome := 0, floorExpense := 0,
   adjustedTaxableIncome := 160000}

theorem prior_receipts_dollar :
    let delta := fun n => (checkBusiness (grossSample n)).toOption.map
      (fun x => (x.federalAllowed,x.californiaCurrent))
    delta 0 = some (75000,75000) ∧ delta 1 = some (48000,75000) := by decide +kernel

end TaxLaw.Interest
