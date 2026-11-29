import TaxLaw.ResidenceClauses
namespace TaxLaw.Rebuilding
open Lean
open Disposition
/-- Dollars. Gross includes proceeds paid to creditors. Pool the
    *remaining* proceeds only after removing unscheduled contents
    and the §121 exclusion on the home itself. -/
structure Accounting where
  grossRealized : Nat
  grossGain : Nat
  homeExcluded : Nat
  realizedFor1033 : Nat
  gainFor1033 : Nat
  qualifyingReinvestment : Nat
  currentlyRecognized : Nat
  deferred : Nat
  taxBasisOfQualifiedPurchases : Nat
  deriving Repr, ToJson, DecidableEq

def proceeds (gross gain excluded eligible : Nat) (elected : Bool) : Accounting :=
  let net := gross-excluded
  let taxable := gain-excluded
  let delayed := if elected then Roll.postpone taxable net eligible else 0
  ⟨gross,gain,excluded,net,taxable,eligible,taxable-delayed,delayed,eligible-delayed⟩

theorem section_order (gross gain excluded costs : Nat) (e : Bool)
    (ok : excluded ≤ gain) (basis : gain ≤ gross) :
    let a := proceeds gross gain excluded costs e
    DwellingSale.rule false (.amountRealized1033 gross excluded) =
      .involuntaryAsSaleRealizedFor1033 a.realizedFor1033 ∧
    a.homeExcluded+a.currentlyRecognized+a.deferred = gain ∧
    a.taxBasisOfQualifiedPurchases+a.deferred = costs ∧
    a.currentlyRecognized = (if e then min (gain-excluded) (gross-excluded-costs) else gain-excluded) := by
  refine ⟨rfl,?_⟩
  cases e <;> simp [proceeds,Roll.postpone] <;> omega

theorem replacement_threshold (gross gain excluded costs : Nat) (h : excluded < gain) :
    (proceeds gross gain excluded costs true).currentlyRecognized = 0 ↔
      gross ≤ excluded+costs := by
  simp [proceeds,Roll.postpone]; omega

theorem connects_money (state : Bool) (x : MoneyEvent) (gross gain excluded : Nat)
    (out : x.totalRealized = gross-excluded) (base : x.gain = gain-excluded) :
    let t := moneyTerms state x
    let a := proceeds gross gain excluded t.acceptedCosts.sum x.elected
    a.currentlyRecognized = t.recognized ∧ a.deferred = t.deferred := by
  simp [moneyTerms,proceeds,out,base]

-- Reg. §1.121-4(d)(4), using the unchanged arithmetic only.
theorem fire_example :
    proceeds 400000 320000 250000 100000 true =
    ⟨400000,320000,250000,150000,70000,100000,50000,20000,80000⟩ := by decide

/-- Proportional adjusted bases, with no rounding per asset. -/
structure Shares where
  denominator : Nat
  numerators : List Nat
  deriving Repr, ToJson, DecidableEq

def allocate (weights : List Nat) (amount : Nat) : Shares :=
  ⟨max 1 weights.sum,weights.map (· * amount)⟩

theorem share_total (w : List Nat) (n : Nat) (h : n ≤ w.sum) :
    (allocate w n).numerators.sum = n*(allocate w n).denominator ∧
    (allocate w n).numerators.length = w.length ∧ 0 < (allocate w n).denominator := by
  have sum : ∀ xs : List Nat, (xs.map (· * n)).sum = xs.sum*n := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih => simp [ih,Nat.add_mul]
  simp only [allocate,sum,List.length_map]
  by_cases zero : w.sum = 0
  · have e : n = 0 := by omega
    simp [zero,e]
  · rw [Nat.max_eq_right (show 1 ≤ w.sum by omega),Nat.mul_comm w.sum]
    simp; omega

theorem new_bases (costs : List Nat) (deferred : Nat) (h : deferred ≤ costs.sum) :
    let s := allocate costs (costs.sum-deferred)
    (s.denominator,s.numerators) = basisByCost costs deferred ∧
    s.numerators.sum+deferred*s.denominator = costs.sum*s.denominator := by
  refine ⟨rfl,?_⟩
  rw [(share_total costs _ (Nat.sub_le _ _)).1,←Nat.add_mul,Nat.sub_add_cancel h]
end TaxLaw.Rebuilding
