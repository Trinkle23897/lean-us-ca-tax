import TaxLaw.SmallStock
import TaxLaw.IndividualRules
import TaxLaw.Capital

namespace TaxLaw.Roll
open Lean
/-! §§1045,1202(c),1223(13), RTC §18038.4. No ordinary income,
    entity allocation, deferred prior basis, installment or concurrent
    §1202 exclusion. One direct gain lot, multiple cost-basis purchases.
    "Qualified" on a purchase includes the FIRST six months for
    §1202(c)(2), separately from all applicable redemption windows. -/
structure Replacement where
  date : Date
  cost : Nat
  previouslyUsedCost : Nat
  qsbsFirstSixAndRedemptions : Option Bool
  deriving ToJson, FromJson, Repr

def window (sold bought : Date) : Bool :=
  civilDay sold ≤ civilDay bought && civilDay bought < civilDay sold + 60

def available (sold : Date) (p : Replacement) : Nat :=
  if window sold p.date && p.qsbsFirstSixAndRedemptions == some true then
    p.cost - p.previouslyUsedCost else 0

theorem window_ends (s t u : Date) (a : civilDay t = civilDay s + 59)
    (b : civilDay u = civilDay s + 60) : window s t = true ∧ window s u = false := by
  simp [window,a,b]

-- Reinvesting only the GAIN is not the statutory test.
def postpone (gain realized cost : Nat) : Nat := gain - (realized - cost)

theorem gain_conservation (g r c : Nat) (limit : g ≤ r) :
    postpone g r c + min g (r-c) = g ∧ postpone g r c ≤ c ∧
    (g > 0 → (postpone g r c = g ↔ r ≤ c)) := by
  unfold postpone; omega

structure LotBasis where
  eligibleCost : Nat
  deferred : Nat
  federalBasis : Nat
  stateBasis : Nat
  deriving DecidableEq, Repr, ToJson

-- For the joint return no portion of purchase cost has been used
-- before this sale. The reductions run in acquisition order.
def assign (sold : Date) (n : Nat) : List Replacement → List LotBasis
  | [] => []
  | p :: tail =>
    let c := available sold p
    let used := min n c
    ⟨c,used,p.cost-used,p.cost⟩ :: assign sold (n-used) tail

def costTotal (d : Date) (xs : List Replacement) := (xs.map (available d)).sum

theorem assigned_once (d : Date) (xs : List Replacement) (n : Nat) :
    ((assign d n xs).map (·.deferred)).sum = min n (costTotal d xs) := by
  induction xs generalizing n with
  | nil => simp [assign,costTotal]
  | cons p tail ih =>
    let first := min n (available d p)
    have rest := ih (n-first)
    change first + ((assign d (n-first) tail).map (·.deferred)).sum =
      min n (available d p + costTotal d tail)
    unfold first at *; omega

theorem basis_difference (d : Date) (xs : List Replacement) (n : Nat) :
    ∀ z ∈ assign d n xs, z.federalBasis + z.deferred = z.stateBasis := by
  induction xs generalizing n with
  | nil => simp [assign]
  | cons p ps ih =>
    have h : available d p ≤ p.cost := by unfold available; split <;> omega
    rw [assign]
    intro z member
    rcases List.mem_cons.mp member with h' | h'
    · subst z; dsimp; omega
    · exact ih _ _ h'

structure Sale where
  original : QSBS.Stock
  amountRealized : Nat
  elective1045 : Bool
  purelyCapitalDirectEqualBasisAndChronologyVerified : Bool
  purchases : List Replacement
  deriving ToJson, FromJson, Repr

def moreThanSix (s : QSBS.Stock) : Bool :=
  s.sold.stamp > (ISO.afterMonths s.issued 6).stamp

structure Result where
  passesElectionAndOriginal : Bool
  longTerm : Bool
  qualifyingCost : Nat
  postponed : Nat
  federalGain : Nat
  californiaGain : Nat
  bases : List LotBasis
  deriving DecidableEq, Repr, ToJson

def transfer (a : Sale) (stockQualified : Bool) : Result :=
  let s := a.original
  let ok := a.elective1045 && stockQualified && moreThanSix s
  let cost := costTotal s.sold a.purchases
  let p := if ok then postpone s.gain a.amountRealized cost else 0
  ⟨ok, decide (s.sold.stamp > (ISO.afterMonths s.issued 12).stamp),cost,p,
    s.gain-p,s.gain,assign s.sold p a.purchases⟩

theorem both_books (a : Sale) (q : Bool) (gain : a.original.gain ≤ a.amountRealized) :
    let r := transfer a q
    r.californiaGain = r.federalGain + r.postponed ∧
      (r.bases.map (·.deferred)).sum = r.postponed := by
  have h := gain_conservation _ _ (costTotal a.original.sold a.purchases) gain
  simp only [transfer,assigned_once]; split <;> omega

def ordered : List Replacement → Bool
  | [] | [_] => true
  | a::b::tail => a.date.stamp ≤ b.date.stamp && ordered (b::tail)

def calculate (a : Sale) : Except String Result := do
  let s := a.original
  QSBS.checkDirect s
  if !a.purelyCapitalDirectEqualBasisAndChronologyVerified || !(ISO.afterMonths s.issued 6).valid ||
      s.gain == 0 || s.gain > a.amountRealized ||
      QSBS.tier s.issued.stamp s.sold.stamp != .unavailable then
    throw "Direct, positive gain only. Review the actual holding dates, ordinary income, separate bases or simultaneous 1202 exclusion."
  if !ordered a.purchases || a.purchases.any (fun p => !p.date.valid || p.previouslyUsedCost != 0 ||
      (window s.sold p.date && p.qsbsFirstSixAndRedemptions.isNone)) then
    throw "Order new cost-basis purchases, verify their first six months and all redemption conditions and exclude previously used lots"
  let qs ← if a.elective1045 && moreThanSix s then QSBS.qualified s else pure false
  return transfer a qs

def enter (b : Capital.SalesTotal) (x : Option Result) (ca : Bool) : Capital.SalesTotal :=
  match x with
  | none => b
  | some r =>
    let n := if ca then r.californiaGain else r.federalGain
    let add := fun (g : Capital.Gains) =>
      if r.longTerm then {g with long := g.long+n} else {g with short := g.short+n}
    {b with regular := add b.regular,alternative := add b.alternative}

end TaxLaw.Roll
