import TaxLaw.StatutoryCheck
import TaxLaw.BusinessDays

namespace TaxLaw.CheckFederalRecovery
open Lean StatutoryCheck

open California (Date)

-- One prior year and one pool of recoveries. For a partly charged
-- off debt, first collect the undeducted basis. Interest and gain
-- above the old deduction are accounted for separately.
inductive Pool where
  | ordinaryAnd531And541 | accumulatedEarningsOnly | holdingCompanyOnly
  deriving Repr, DecidableEq, ToJson, FromJson

structure Carry where
  withItemCents : Nat
  withoutItemCents : Nat
  finalDay : Option Date
  deriving Repr, ToJson, FromJson

def live (first : Date) (c : Carry) :=
  if c.finalDay.all (fun d => d.stamp ≥ first.stamp) then c.withItemCents - c.withoutItemCents else 0

def carryUsed (first : Date) (c : Carry) :=
  if c.finalDay.any (fun d => d.stamp < first.stamp) then 0
  else ((c.withItemCents : Int) - c.withoutItemCents).toNat

theorem survival (d : Date) (c : Carry) : live d c = carryUsed d c := by
  cases e : c.finalDay <;> simp [live,carryUsed,e] <;> (try split) <;> (try split) <;> omega

-- A deduction is measured in dollars of income sheltered, not in
-- tax dollars. Use a recomputed income base or split a mixed-tax
-- case into intervals with uniform marginal effect.
inductive Used where
  | bases (regularWithout regularWith alternativeWithout alternativeWith : Int)
  | interval (deductionCents taxWithoutCents taxWithCents : Nat)
  deriving Repr, ToJson, FromJson

def covered : Used → Nat
  | .bases a b c d => max (a.toNat-b.toNat) (c.toNat-d.toNat)
  | .interval n a b => if a > b then n else 0

def shelter : Used → Nat
  | .bases a b c d =>
    let u := max 0 a - max 0 b
    let v := max 0 c - max 0 d
    if u < v then v.toNat else u.toNat
  | .interval n a b => if b ≥ a then 0 else n

theorem protected_amount (p : Used) : covered p = shelter p := by
  cases p <;> simp only [covered,shelter] <;> split <;> (try split) <;> omega

structure Deduction where
  taxes : Pool
  deductedCents : Nat
  aggregatePreviouslyRecoveredCents : Nat
  excludedEarlierCents : Nat
  undeductedBasisFirstCents : Nat
  receivedCents : Nat
  originalAndCarryYears : List Used
  unconsumedBalances : List Carry
  deriving Repr, ToJson, FromJson

inductive CreditKind where
  | investment46 | foreign | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Adjustment where
  kind : CreditKind
  downwardOrSimilar : Bool
  priorAllowableCents : Nat
  revisedAllowableCents : Nat
  priorTaxAsClaimedCents : Nat
  priorTaxWithoutDifferenceCents : Nat
  unconsumedBalances : List Carry
  deriving Repr, ToJson, FromJson

-- Rev. Rul. 2019-11. Recompute SALT subject to the original
-- year's cap and alternative income/sales tax election. Other
-- credits, AMT or a negative taxable income use Deduction above.
structure LocalRefund where
  priorItemized : Bool
  originalItemsCents : Nat
  recomputedItemsCents : Nat
  availableStandardCents : Nat
  refundCents : Nat
  deriving Repr, ToJson, FromJson

inductive Item where
  | recovery (d : Deduction)
  | adjustment (a : Adjustment)
  | localRefund (r : LocalRefund)
  deriving Repr, ToJson, FromJson

structure Facts where
  firstDay : Date
  lastPriorDay : Date
  item : Item
  deriving Repr, ToJson, FromJson

inductive Result where
  | deduction (taxes : Pool) (excludedCents includibleCents outsideRecoveryCents : Nat)
  | localTaxResult (notReportableCents includibleCents : Nat)
  | taxIncrease (cents : Nat)
  deriving Repr, DecidableEq, ToJson

def balancesOK (xs : List Carry) := xs.all (fun c => c.finalDay.all Date.valid)

def complete (x : Facts) :=
  x.firstDay.valid2025 && x.lastPriorDay.valid && x.lastPriorDay.stamp < x.firstDay.stamp &&
    match x.item with
    | .recovery d => balancesOK d.unconsumedBalances && d.excludedEarlierCents ≤ d.aggregatePreviouslyRecoveredCents &&
        d.aggregatePreviouslyRecoveredCents ≤ d.deductedCents
    | .adjustment a => balancesOK a.unconsumedBalances
    | .localRefund _ => true

def resolve (first : Date) : Item → Outcome Result
  | .recovery d =>
    let used := (d.originalAndCarryYears.map covered).sum + (d.unconsumedBalances.map (live first)).sum
    let got := min (d.receivedCents - d.undeductedBasisFirstCents) (d.deductedCents - d.aggregatePreviouslyRecoveredCents)
    let excluded := min got (d.deductedCents-used-d.excludedEarlierCents)
    .ordinary (.deduction d.taxes excluded (got-excluded) (d.receivedCents-got))
  | .adjustment a =>
    if !a.downwardOrSimilar || a.kind != .other then .outside else
    let attributable := a.priorAllowableCents-a.revisedAllowableCents
    let used := a.priorTaxWithoutDifferenceCents-a.priorTaxAsClaimedCents +
      (a.unconsumedBalances.map (live first)).sum
    .special (.taxIncrease (min used attributable))
  | .localRefund r =>
    let included := if r.priorItemized then min r.refundCents
      (r.originalItemsCents - max r.availableStandardCents r.recomputedItemsCents) else 0
    .ordinary (.localTaxResult (r.refundCents-included) included)

def prescribed (first : Date) : Item → Outcome Result
  | .recovery d =>
    let ableToDisallow := d.deductedCents - (d.unconsumedBalances.map (carryUsed first)).sum -
      (d.originalAndCarryYears.map shelter).sum
    let got := min (d.deductedCents - d.aggregatePreviouslyRecoveredCents)
      (d.receivedCents-d.undeductedBasisFirstCents)
    let taxable := got - (ableToDisallow - d.excludedEarlierCents)
    .ordinary (.deduction d.taxes (got-taxable) taxable (d.receivedCents-got))
  | .adjustment a =>
    if a.kind = .investment46 ∨ a.kind = .foreign ∨ a.downwardOrSimilar = false then .outside else
    let lower := a.priorAllowableCents-a.revisedAllowableCents
    let unaffected := lower - (a.unconsumedBalances.map (carryUsed first)).sum -
      (a.priorTaxWithoutDifferenceCents-a.priorTaxAsClaimedCents)
    .special (.taxIncrease (lower-unaffected))
  | .localRefund r =>
    let limit := min (r.originalItemsCents-r.recomputedItemsCents)
      (r.originalItemsCents-r.availableStandardCents)
    let excluded := if r.priorItemized then r.refundCents - limit else r.refundCents
    .ordinary (.localTaxResult excluded (r.refundCents-excluded))

theorem recoverable (d : Date) (p : Item) : resolve d p = prescribed d p := by
  have c := funext (survival d)
  have h := funext protected_amount
  cases p with
  | recovery t => simp [resolve,prescribed,c,h]; omega
  | adjustment a =>
    cases k : a.kind <;> cases z : a.downwardOrSimilar <;> simp [resolve,prescribed,k,z,c]; omega
  | localRefund r => cases z : r.priorItemized <;> simp [resolve,prescribed,z]; omega

def dates := "Verify original and current tax periods, previously excluded balances and carry expiration"
def run (x : Facts) := if complete x then resolve x.firstDay x.item else .needs dates

def law (x : Facts) (y : Outcome Result) : Prop :=
  complete x = false ∧ y = .needs dates ∨ complete x = true ∧ y = prescribed x.firstDay x.item

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  simp only [run,law,recoverable]
  grind

def first : Date := ⟨2025,1,1⟩
def claim : Deduction :=
  ⟨.ordinaryAnd531And541,800000,100000,100000,20000,550000,[.bases 1900000 1500000 0 0],
    [⟨200000,50000,some first⟩]⟩

theorem last_day_and_prior_exclusions :
    resolve first (.recovery claim) = .ordinary (.deduction .ordinaryAnd531And541 150000 380000 20000) ∧
    resolve ⟨2025,1,2⟩ (.recovery claim) = .ordinary (.deduction .ordinaryAnd531And541 300000 230000 20000) ∧
    resolve first (.localRefund ⟨true,1250000,1150000,1200000,100000⟩) =
      .ordinary (.localTaxResult 50000 50000) ∧
    resolve first (.adjustment ⟨.foreign,true,100000,0,100000,200000,[]⟩) = .outside :=
  by decide +kernel

def recovery := rule law run agrees ⟨first,⟨2023,12,31⟩,.recovery claim⟩

end TaxLaw.CheckFederalRecovery
