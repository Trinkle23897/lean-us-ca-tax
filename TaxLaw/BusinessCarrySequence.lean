import TaxLaw.BusinessCreditEffects
import TaxLaw.DeductedBalances

namespace TaxLaw.BusinessCreditsLaw
open Lean

inductive CarryPool where
  | ordinary | marginal45I | applicable6417 | secondBio40
  deriving Repr, DecidableEq, ToJson, FromJson

def originalPool : CarryPool → Improvement.CreditClass
  | .ordinary | .secondBio40 => .ordinary
  | .marginal45I => .marginalOil
  | .applicable6417 => .applicable6417

/-- One taxpayer, one vintage and one ordered component. Years number
    consecutive calendar taxable years. Other §38 priority and applicable
    component limits must first be reconciled, including recapture. -/
structure Vintage where
  pool : CarryPool
  firstAllowanceYear : Nat
  year : Nat
  currentComponent : Nat
  seniorCarryforward : Nat
  limitForPool38c : Nat
  deriving Repr, ToJson, FromJson

def unusedCurrent (v : Vintage) :=
  min v.currentComponent (v.seniorCarryforward + v.currentComponent - v.limitForPool38c)

theorem older_lots_keep_vintage (v : Vintage) :
    unusedCurrent v = v.currentComponent - (v.limitForPool38c - v.seniorCarryforward) := by
  unfold unusedCurrent
  omega

def earliest (v : Vintage) :=
  Improvement.oldest v.firstAllowanceYear v.year (originalPool v.pool)
def lastCarryYear (v : Vintage) :=
  if v.pool == .secondBio40 then min 2027 (v.year+20) else v.year+20
def availableYears (v : Vintage) :=
  List.range' (earliest v) (v.year-earliest v) ++ List.range' (v.year+1) (lastCarryYear v-v.year)

structure Target where
  year : Nat
  limit38c : Nat
  olderForwards : Nat
  targetCurrent : Nat
  olderCarrybacks : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def priorUse (origin : Nat) (t : Target) :=
  if t.year < origin then t.olderForwards+t.targetCurrent+t.olderCarrybacks else t.olderForwards
def targetRoom (origin : Nat) (t : Target) := t.limit38c-priorUse origin t

structure Allocation where
  year : Nat
  priority : Nat
  available : Nat
  absorbed : Nat
  deriving Repr, DecidableEq, ToJson

def applications (origin : Nat) : Nat → List Target → List Allocation
  | _, [] => []
  | left, t::ts =>
    let room := targetRoom origin t
    let used := min left room
    ⟨t.year,priorUse origin t,room,used⟩ :: applications origin (left-used) ts

def totalAbsorbed (uses : List Allocation) := (uses.map Allocation.absorbed).sum

theorem carry_conservation (origin dollars : Nat) (years : List Target) :
    totalAbsorbed (applications origin dollars years) =
      min dollars (years.map (targetRoom origin)).sum := by
  induction years generalizing dollars with
  | nil => simp [applications,totalAbsorbed]
  | cons t ts ih =>
    simp only [applications,totalAbsorbed,List.map_cons,List.sum_cons] at *
    rw [ih]
    omega

theorem priority_per_target (v : Vintage) (t : Target) (balance : Nat)
    (inRange : t.year ≠ v.year ∧ earliest v ≤ t.year ∧ t.year ≤ v.year+20) :
    let w := Improvement.ClaimWindow.mk (originalPool v.pool) v.firstAllowanceYear
      v.year t.year balance (targetRoom v.year t)
    Improvement.allowedCarry w = min balance (targetRoom v.year t) := by
  obtain ⟨ne,bound,upper⟩ := inRange
  unfold earliest at bound
  simp [Improvement.allowedCarry,Improvement.inWindow,ne,bound,upper]

structure CarryHistory where
  vintage : Vintage
  assessed : List Target
  singleOrderedComponentAndYearLimitsConfirmed : Bool
  deriving Repr, ToJson, FromJson

-- Only a continuous prefix can be evaluated. A missing middle year might
-- absorb a credit before the target and cannot be replaced with zero.
def verifiedHistory (x : CarryHistory) :=
  let v := x.vintage
  x.singleOrderedComponentAndYearLimitsConfirmed && 5 < v.year && v.year ≤ 2025 &&
    v.firstAllowanceYear ≤ v.year &&
    (v.pool != .secondBio40 || (v.firstAllowanceYear ≥ 2009 && v.year ≤ 2024)) &&
    x.assessed.all (·.year ≤ 2025) &&
    (x.assessed.map Target.year) == (availableYears v).take x.assessed.length

def accountedYears (x : CarryHistory) := applications x.vintage.year (unusedCurrent x.vintage) x.assessed
def unabsorbed (x : CarryHistory) := unusedCurrent x.vintage - totalAbsorbed (accountedYears x)
def remainingYears (x : CarryHistory) := (availableYears x.vintage).drop x.assessed.length

theorem no_lost_dollars (x : CarryHistory) :
    unabsorbed x + totalAbsorbed (accountedYears x) = unusedCurrent x.vintage := by
  unfold unabsorbed accountedYears
  rw [carry_conservation]
  omega

def applicableWindow : CarryHistory :=
  ⟨⟨.applicable6417,2025,2025,800,200,500⟩,
   [⟨2022,100,40,30,10⟩,⟨2023,100,40,30,30⟩,⟨2024,500,50,75,5⟩],true⟩
def firstPortionWindow : CarryHistory :=
  ⟨⟨.ordinary,2025,2025,800,200,500⟩,[],true⟩

theorem new_portion_exceptions :
    verifiedHistory applicableWindow ∧ verifiedHistory firstPortionWindow ∧
    (accountedYears applicableWindow).map Allocation.absorbed = [20,0,370] ∧
    unabsorbed applicableWindow = 110 ∧ unabsorbed firstPortionWindow = 500 ∧
    verifiedHistory {applicableWindow with assessed := applicableWindow.assessed.drop 1} = false := by
  decide +kernel

end TaxLaw.BusinessCreditsLaw
