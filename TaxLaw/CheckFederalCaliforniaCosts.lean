import TaxLaw.CheckAlternatives
import TaxLaw.StateRecoveryAdjustments
import TaxLaw.LossLimits

namespace TaxLaw.CheckFederalCaliforniaCosts
open Lean StatutoryCheck

open ExpenseLaw

/-- The debt limits refer to a modern qualified mortgage, before applying
    the residence-value test. They are debt amounts, not interest dollars. -/
inductive Interest where
  | insuranceAsInterest
  | acquisitionAndEquityCaps (marriedSeparately : Bool)
  | business (otherwiseAllowed : Nat) (deniedFederallyBy163j : Nat)
  deriving Repr, ToJson, FromJson

inductive Relief where
  | noInterestTreatment
  | debtCeilings (acquisition equity : Nat)
  | allowed (stateTotal increaseOverFederal : Nat)
  deriving Repr, DecidableEq, ToJson

def mismatch : Outcome Relief := .needs "Reconcile the disallowance and otherwise deductible interest."

def cost : Interest → Outcome Relief
  | .insuranceAsInterest => .ordinary .noInterestTreatment
  | .acquisitionAndEquityCaps split =>
    let n := if split then 50000 else 100000
    .ordinary (.debtCeilings (10*n) n)
  | .business allowed denied =>
    if denied ≤ allowed then .ordinary (.allowed allowed denied) else mismatch

def InterestRule : Interest → Outcome Relief → Prop
  | .insuranceAsInterest, y => y = .ordinary .noInterestTreatment
  | .acquisitionAndEquityCaps split, y =>
    (split ∧ y = .ordinary (.debtCeilings 500000 50000)) ∨
    (¬split ∧ y = .ordinary (.debtCeilings 1000000 100000))
  | .business n k, y =>
    (n < k ∧ y = mismatch) ∨ (k ≤ n ∧ y = .ordinary (.allowed n (n - (n - k))))

theorem interest_agrees (x : Interest) (y : Outcome Relief) :
    cost x = y ↔ InterestRule x y := by
  cases x <;> simp [cost, InterestRule] <;> grind

def interest := rule _ cost interest_agrees (.business 175000 42000)

inductive Expense where
  | tertiary193
  | intangibleWell (oilOrGas : Bool) (paidOrIncurred : California.Date)
  deriving Repr, ToJson, FromJson
inductive Restriction where
  | depreciationOnly | no263c | ordinary263cTest
  deriving Repr, DecidableEq, ToJson

def checkDay : Outcome Restriction := .needs "Verify the controlling date under the taxpayer's accounting method."

def expense : Expense → Outcome Restriction
  | .tertiary193 => .ordinary .depreciationOnly
  | .intangibleWell false _ => .ordinary .ordinary263cTest
  | .intangibleWell true d =>
    if !d.valid then checkDay
    else if d.year ≥ 2024 then .special .no263c else .ordinary .ordinary263cTest

def Drilling : Expense → Outcome Restriction → Prop
  | .tertiary193, y => y = .ordinary .depreciationOnly
  | .intangibleWell oil d, y =>
    ((¬oil ∨ (d.valid ∧ d.year < 2024)) ∧ y = .ordinary .ordinary263cTest) ∨
    (oil ∧ ((¬d.valid ∧ y = checkDay) ∨ (d.valid ∧ 2024 ≤ d.year ∧ y = .special .no263c)))

theorem expense_agrees (x : Expense) (y : Outcome Restriction) :
    expense x = y ↔ Drilling x y := by
  cases x with
  | tertiary193 => simp [expense, Drilling, eq_comm]
  | intangibleWell oil d => cases oil <;> simp [expense, Drilling] <;> grind

def wells := rule _ expense expense_agrees (.intangibleWell true ⟨2025,5,30⟩)

/-- Test each §168 modification separately. For a facility the output
    identifies the required state certifier for the given pollution. -/
inductive Capital where
  | address (question : Point168)
  | vines (facts : Machine.Vines)
  | facility (locatedInState air : Bool)
  deriving Repr, ToJson, FromJson

inductive Change where
  | directive (effect : Revision)
  | evidence (effect : VineEffect)
  | no169 | stateAirResourcesBoard | stateWaterResourcesControlBoard
  deriving Repr, DecidableEq, ToJson

def amend (v : Revision) : Outcome Change := .ordinary (.directive v)
def vineyard (v : VineEffect) : Outcome Change := .ordinary (.evidence v)

def classify : Capital → Outcome Change
  | .address p => liftAnswer (substitute168 p) amend .outside
  | .vines p =>
    if p.year > 2025 then .outside
    else liftAnswer (replacement false p) vineyard .outside
  | .facility inside air =>
    if !inside then .special .no169
    else .ordinary (if air then .stateAirResourcesBoard else .stateWaterResourcesControlBoard)

def Depreciation : Capital → Outcome Change → Prop
  | .address p, y => liftLaw (Modification168 p) amend .outside y
  | .vines p, y => (p.year ≤ 2025 ∧ liftLaw (ClaimingReplacement false p) vineyard .outside y) ∨
      (p.year > 2025 ∧ y = .outside)
  | .facility localPlant air, y =>
    (¬localPlant ∧ y = .special .no169) ∨ (localPlant ∧
      ((air ∧ y = .ordinary .stateAirResourcesBoard) ∨
       (¬air ∧ y = .ordinary .stateWaterResourcesControlBoard)))

theorem capital_agrees (x : Capital) (y : Outcome Change) :
    classify x = y ↔ Depreciation x y := by
  cases x with
  | address p => exact lift_agrees _ _ _ _ _ (specific_before_general p)
  | vines p =>
    have h := lift_agrees _ _ vineyard .outside y (retain_vine_evidence false p)
    simp [classify, Depreciation, ← h]
    grind
  | facility a b => cases a <;> cases b <;> simp [classify, Depreciation, eq_comm]

def property := rule Depreciation classify capital_agrees (.vines (vineyardIn 2025))

/-- All amounts in whole dollars. Remove income, gains and deductions for
    employee services before applying the excess business loss threshold. -/
structure Business where
  corporateTaxpayer : Bool
  joint : Bool
  deductionsAndReceiptsNetIncludingEmployment : Int
  employmentIncomeAndGains : Nat
  employmentDeductions : Nat
  priorExcess : Nat
  deriving Repr, ToJson, FromJson

def net (x : Business) :=
  x.deductionsAndReceiptsNetIncludingEmployment - x.employmentIncomeAndGains + x.employmentDeductions

structure Carry where
  threshold : Nat
  netBusinessBeforePrior : Int
  excessIncludingPrior : Nat
  unreleasedAfterForm3461 : Nat
  deriving Repr, DecidableEq, ToJson

def aggregate (x : Business) : Carry :=
  let v := net x
  let t := Loss.threshold x.joint
  ⟨t,v,((x.priorExcess:Int) - v - t).toNat,(Loss.resolve true x.joint v x.priorExcess).leavesAsExcess⟩

def Excess (x : Business) (c : Carry) : Prop :=
  c.threshold = (if x.joint then 626000 else 313000) ∧
  c.netBusinessBeforePrior + x.employmentIncomeAndGains =
    x.deductionsAndReceiptsNetIncludingEmployment + x.employmentDeductions ∧
  (c.excessIncludingPrior:Int) = max 0 ((x.priorExcess:Int)-c.netBusinessBeforePrior-c.threshold) ∧
  (if c.netBusinessBeforePrior < 0 then c.unreleasedAfterForm3461 = c.excessIncludingPrior
   else c.unreleasedAfterForm3461 = x.priorExcess - c.netBusinessBeforePrior.toNat)

theorem excess_fields (x : Business) (c : Carry) : aggregate x = c ↔ Excess x c := by
  obtain ⟨t,v,a,b⟩ := c
  simp only [aggregate, Carry.mk.injEq, Excess, Loss.resolve, Loss.priorRoom, Loss.excess,
    ↓reduceIte, net, Loss.threshold]
  split <;> split <;> split <;> omega

def reconciled (c : Carry) : Outcome Carry :=
  if c.excessIncludingPrior = c.unreleasedAfterForm3461 then .ordinary c else .special c

def business (x : Business) :=
  if x.corporateTaxpayer then .outside else reconciled (aggregate x)

theorem business_agrees (x : Business) (y : Outcome Carry) :
    business x = y ↔ (x.corporateTaxpayer ∧ y = .outside) ∨
      (¬x.corporateTaxpayer ∧ ∃ c, Excess x c ∧ y = reconciled c) := by
  by_cases h : x.corporateTaxpayer <;> simp [business, h, ← excess_fields, eq_comm]

def wageEarners : Business := ⟨false,true,250000,950000,30000,12000⟩
def losses := rule _ business business_agrees wageEarners

theorem wages_do_not_absorb_carry :
    business wageEarners = .ordinary ⟨626000,-670000,56000,56000⟩ ∧
    business ⟨false,false,1000,0,0,2000⟩ = .special ⟨313000,1000,0,1000⟩ :=
  by decide +kernel

theorem different_treatment_of_wells :
    expense (.intangibleWell true ⟨2023,12,31⟩) = .ordinary .ordinary263cTest ∧
    expense (.intangibleWell true ⟨2024,1,1⟩) = .special .no263c ∧
    expense (.intangibleWell false ⟨2025,2,1⟩) = .ordinary .ordinary263cTest :=
  by decide +kernel

theorem bonus_excluded :
    classify (.address (sub168 ["k","1"])) = .ordinary (.directive .disapply) ∧
    classify (.facility false true) = .special .no169 :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaCosts
