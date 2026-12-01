import TaxLaw.CheckCorporateSalesDates
import TaxLaw.ChangedProductionUse
import TaxLaw.BonusAndRegularRecovery

namespace TaxLaw.CheckCorporate.InvestmentYear
open Lean StatutoryCheck
open California (Date)

namespace Expensing

structure Facts where
  qualifyingCostPlaced : Nat
  electedCostAfterIndividualLimits : Nat
  activeTaxableIncomeBefore179 : Int
  priorUnusedIncomeLimited : Nat
  deriving Repr, ToJson, FromJson

structure Result where
  aggregateLimit : Nat
  currentDeduction : Nat
  priorDeduction : Nat
  carried : Nat
  overDollarLimit : Nat
  deriving Repr, DecidableEq, ToJson

def valid (x : Facts) : Bool :=
  x.electedCostAfterIndividualLimits ≤ x.qualifyingCostPlaced

def missing := "Elected costs included in the 2025 service-year total"

def result (x : Facts) : Result :=
  let limit := 2500000 - (x.qualifyingCostPlaced - 4000000)
  let pool := min limit x.electedCostAfterIndividualLimits
  let ceiling := min limit x.activeTaxableIncomeBefore179.toNat
  let used := min pool ceiling
  let prior := min x.priorUnusedIncomeLimited (ceiling-used)
  ⟨limit,used,prior,pool-used + (x.priorUnusedIncomeLimited-prior),
    x.electedCostAfterIndividualLimits-pool⟩

def Terms (x : Facts) (z : Result) : Prop :=
  z.aggregateLimit = min 2500000 (6500000-x.qualifyingCostPlaced) ∧
  z.currentDeduction = min x.activeTaxableIncomeBefore179.toNat
    (min x.electedCostAfterIndividualLimits z.aggregateLimit) ∧
  z.priorDeduction = min (min (z.aggregateLimit-z.currentDeduction)
    (x.activeTaxableIncomeBefore179.toNat-z.currentDeduction)) x.priorUnusedIncomeLimited ∧
  z.overDollarLimit = x.electedCostAfterIndividualLimits-z.aggregateLimit ∧
  z.carried + z.overDollarLimit + z.currentDeduction + z.priorDeduction =
    x.electedCostAfterIndividualLimits + x.priorUnusedIncomeLimited

private theorem balance (limit elected income carry : Nat) :
    let pool := min limit elected
    let used := min pool (min limit income)
    let prior := min carry (min limit income - used)
    used = min income (min elected limit) ∧
    prior = min (min (limit-used) (income-used)) carry ∧
    elected - pool = elected - limit ∧
    pool - used + (carry-prior) + (elected-pool) + used + prior = elected + carry := by
  dsimp
  constructor
  · omega
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem calculation (x : Facts) : Terms x (result x) := by
  unfold Terms
  constructor
  · have formula (base atCost total : Nat) :
        base - (total-atCost) = min base (base + atCost - total) := by omega
    exact formula 2500000 4000000 x.qualifyingCostPlaced
  · exact balance (2500000 - (x.qualifyingCostPlaced - 4000000))
      x.electedCostAfterIndividualLimits x.activeTaxableIncomeBefore179.toNat x.priorUnusedIncomeLimited

theorem unique (x : Facts) {w z : Result} (hw : Terms x w) (hz : Terms x z) : w = z := by
  cases w
  cases z
  simp only [Terms,Result.mk.injEq] at *
  grind

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  exact ⟨fun h => h ▸ calculation x, unique x (calculation x)⟩

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨4100000,2200000,2050000,450000⟩
theorem both_ceilings :
    run ⟨6500000,2500000,2900000,100⟩ = .ordinary ⟨0,0,0,100,2500000⟩ ∧
    run ⟨4000000,2000000,2100000,500000⟩ = .ordinary ⟨2500000,2000000,100000,400000,0⟩ := by
  decide +kernel

end Expensing

namespace Property
open ExpenseLaw

inductive Facts where
  | bonus (asset : SpecialAllowance) (basis : Nat)
  | production (election : FactoryElection)
  deriving Repr, ToJson, FromJson
inductive Result where
  | firstYear (rate : Nat) (chargeCents : Nat)
  | production (deduction : PlantDepreciation)
  deriving Repr, DecidableEq, ToJson
def missing := "2025 qualified property dates, election and designated basis"
def execute : Facts → Option Result
  | .bonus x b => (percentage168 false x).map (fun p => .firstYear p (b*p))
  | .production x => if salesYear x.asset.serviceDate then
        (allowance168n x).map Result.production else none

def Statute : Facts → Result → Prop
  | .bonus x b, .firstYear p m => SpecialRate false x p ∧ m = p*b
  | .production x, .production a => salesYear x.asset.serviceDate ∧ PlantRule x a
  | _, _ => False

theorem first_year (x : Facts) (v : Result) : execute x = some v ↔ Statute x v := by
  cases x <;> cases v <;>
    simp [execute,Statute,Option.map_eq_some_iff,exact_transition,qpp_no_double_allowance,Nat.mul_comm] <;> grind

def run (x : Facts) := finding missing (execute x)
def Law (x : Facts) := Finding missing (Statute x)
theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y :=
  found (first_year x) y

def regime : Rule := rule Law run agrees (.bonus (sameMachine 20) 12000)
end Property

namespace Reduction
open ExpenseLaw
def service := "2025 qualified production property, reasonable share and valid change-of-use dates"
def run (x : Change168) :=
  requireFacts (salesYear x.placed) service (finding service (changeUse x))
def Law (x : Change168) (y : Outcome (Option Restored)) :=
  Supported (salesYear x.placed) service
    (Finding service (fun v => x.valid ∧ ∀ amount, v = some amount ↔ MustRestore x amount) y) y
theorem agrees (x : Change168) (y : Outcome (Option Restored)) : run x = y ↔ Law x y := by
  exact supported Iff.rfl (found (recapture_and_new_basis x) y)
def regime : Rule := rule Law run agrees (newUse 5)
end Reduction

namespace Construction

structure Facts where
  taxYearBegan : Date
  totalEstimatedCosts : Nat
  homeCosts : Nat
  residentialCostsIncludingHome : Nat
  withinTwoYears : Bool
  withinThreeYears : Bool
  meets448c : Bool
  barredCashTaxShelter : Bool
  allocated168k2Property : Bool
  recoveryPeriodYears : Nat
  deriving Repr, ToJson, FromJson

inductive Treatment where
  | exempt460 | residential7030 | regular
  deriving Repr, DecidableEq, ToJson
structure Result where
  method : Treatment
  homeOrResidentialTriggers263A : Bool
  ignoreBonusInCompletionFraction : Bool
  deriving Repr, DecidableEq, ToJson

def home (x : Facts) := decide (x.homeCosts * 5 ≥ x.totalEstimatedCosts * 4)
def dwelling (x : Facts) := decide (x.residentialCostsIncludingHome * 5 ≥ x.totalEstimatedCosts * 4)
def expanded (x : Facts) := decide (x.taxYearBegan.stamp > 20250704)
def exemptByKind (x : Facts) := home x || (expanded x && dwelling x)
def small (x : Facts) := x.meets448c && x.withinTwoYears && !x.barredCashTaxShelter

def valid (x : Facts) : Bool :=
  salesYear x.taxYearBegan && x.totalEstimatedCosts > 0 &&
    x.homeCosts ≤ x.residentialCostsIncludingHome && x.residentialCostsIncludingHome ≤ x.totalEstimatedCosts &&
    (!x.withinTwoYears || x.withinThreeYears)

def missing := "Entry tax year, year-end allocable cost estimates and expected completion period"

def result (x : Facts) : Result :=
  let exempt := exemptByKind x || small x
  ⟨if exempt then .exempt460 else if dwelling x then .residential7030 else .regular,
   exemptByKind x && !(x.meets448c && if home x then x.withinTwoYears else x.withinThreeYears),
   !exempt && x.allocated168k2Property && x.recoveryPeriodYears ≤ 7⟩

def Terms (x : Facts) (z : Result) : Prop :=
  let h := 80*x.totalEstimatedCosts ≤ 100*x.homeCosts
  let r := 80*x.totalEstimatedCosts ≤ 100*x.residentialCostsIncludingHome
  let kind := h ∨ (x.taxYearBegan.stamp ≥ 20250705 ∧ r)
  let exc := kind ∨ (¬x.barredCashTaxShelter ∧ x.withinTwoYears ∧ x.meets448c)
  (if exc then z.method = .exempt460 else if r then z.method = .residential7030
   else z.method = .regular) ∧
  (z.homeOrResidentialTriggers263A ↔ kind ∧
     (¬x.meets448c ∨ (if h then ¬x.withinTwoYears else ¬x.withinThreeYears))) ∧
  (z.ignoreBonusInCompletionFraction ↔ ¬exc ∧ x.allocated168k2Property ∧ x.recoveryPeriodYears ≤ 7)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  have pct (n : Nat) : 80*x.totalEstimatedCosts ≤ 100*n ↔
      4*x.totalEstimatedCosts ≤ 5*n := by omega
  cases z
  simp only [result,Terms,expanded,exemptByKind,small,home,dwelling,Result.mk.injEq,pct]
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,7,5⟩,100,70,80,false,true,false,false,true,7⟩
theorem contract_entry_year :
    let x : Facts := ⟨⟨2025,1,1⟩,100,0,80,false,true,true,false,true,7⟩
    run x = .ordinary ⟨.residential7030,false,true⟩ ∧
    run { x with taxYearBegan := ⟨2025,7,5⟩ } = .ordinary ⟨.exempt460,false,false⟩ := by decide +kernel

end Construction

end TaxLaw.CheckCorporate.InvestmentYear
