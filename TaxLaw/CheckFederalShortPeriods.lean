import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalShortPositions
import TaxLaw.ReviewFederalOrdering

namespace TaxLaw.CheckFederalShortPeriods
open Lean StatutoryCheck

open California (Date)
open CheckFederalShortPositions

structure Reset where
  lot : Nat
  units : Nat
  start : Date
  deriving Repr, DecidableEq, ToJson

def dayOfReset (lot : Lot) (closing : Date) :=
  match lot.disposed with
  | some d => if d.stamp < closing.stamp then d else closing
  | none => closing

def qty (ls : List Lot) := (ls.map Lot.units).sum

def distribute (last : Date) (left : Nat) : List Lot → List Reset
  | [] => []
  | x :: xs =>
    let n := min left x.units
    let rest := distribute last (left-n) xs
    if n = 0 then rest else ⟨x.id,n,dayOfReset x last⟩ :: rest

-- §1233(b)(2) takes the intersection of a lot's cumulative interval
-- with the interval [0, amount sold short).
def cumulative (d : Date) (maximum start : Nat) : List Lot → List Reset
  | [] => []
  | x :: xs =>
    let stop := start+x.units
    let n := min maximum stop - min maximum start
    let tail := cumulative d maximum stop xs
    if n > 0 then ⟨x.id,n,dayOfReset x d⟩ :: tail else tail

theorem reset_intervals (xs : List Lot) (d : Date) (total taken : Nat) :
    distribute d (total-taken) xs = cumulative d total taken xs := by
  induction xs generalizing taken with
  | nil => rfl
  | cons a xs ih =>
    have n : min (total-taken) a.units = min total (taken+a.units)-min total taken := by omega
    have next : total-taken-min (total-taken) a.units = total-(taken+a.units) := by omega
    simp only [distribute,cumulative,next,ih,← n]
    grind

theorem capped_units (xs : List Lot) (d : Date) (n : Nat) :
    ((distribute d n xs).map Reset.units).sum = min n (qty xs) := by
  induction xs generalizing n with
  | nil => simp [distribute,qty]
  | cons a xs ih =>
    simp only [qty,List.map_cons,List.sum_cons] at *
    simp only [distribute]
    split <;> simp only [List.map_cons,List.sum_cons,ih] <;> omega

def assigned (d : Date) (n : Nat) (xs : List Lot) :=
  distribute d n (ReviewFederal.sortedByKey (fun x => x.acquired.stamp) xs)

def ordered (d : Date) (n : Nat) (xs : List Lot) :=
  cumulative d n 0 (xs.mergeSort (fun a b => a.acquired.stamp ≤ b.acquired.stamp))

theorem acquisition_order (d : Date) (n : Nat) (xs : List Lot) :
    assigned d n xs = ordered d n xs := by
  unfold assigned ordered
  rw [ReviewFederal.sorted_by_key_eq]
  exact reset_intervals _ d n 0

def candidates (s : Scope) (d : Date) : Option (List Lot) :=
  (s.holdings.mapM (fun x => (matchLot s d x).map (fun b => if b then [x] else []))).map List.flatten

noncomputable def substantial (s : Scope) (d : Date) :=
  (s.holdings.mapM (fun x => (identical s d x).map (fun b => if b then [x] else []))).map List.flatten

theorem match_all (s : Scope) (d : Date) : candidates s d = substantial s d := by
  simp only [candidates,substantial,related_units]

structure Inventory where
  pairedCommodityUnits : Nat := 0
  forcedShortOnGain : Nat := 0
  forcedLongOnLoss : Nat := 0
  resets : List Reset := []
  deriving Repr, DecidableEq, ToJson

def resettable (s : Scope) (capital : Bool) (x : Lot) :=
  !seasoned s x && (capital || x.acquired.stamp ≤ s.opened.stamp)

-- Under the dealer exception an ordinary cover can still reset
-- capital investment lots held at opening. Later purchases do not.
def pools (s : Scope) (d : Date) (capital put closed : Bool) (xs : List Lot) : Inventory :=
  let paired := min s.units (qty (xs.filter (fun x => closed && commodityPair s d x)))
  let available := s.units-paired
  let eligible := xs.filter (fun x => !(closed && commodityPair s d x))
  let young := eligible.filter (fun x => !seasoned s x)
  let old := eligible.filter (seasoned s)
  let prime := s.holdings.filter (priority s)
  let rest := eligible.filter (fun x => !priority s x && resettable s capital x)
  let resets := assigned d available (prime.filter (resettable s capital)) ++
    assigned d (available-qty prime) rest
  ⟨paired,if capital then min available (qty young) else 0,
    if capital && !put then min available (qty old) else 0,resets⟩

def quantities (s : Scope) (d : Date) (capital put closed : Bool) (xs : List Lot) : Inventory :=
  let n := s.units-qty (xs.filter (fun x => closed && commodityPair s d x))
  let unpaired := xs.filter (fun x => !(closed && commodityPair s d x))
  let deemed := s.holdings.filter (priority s)
  let other := unpaired.filter (fun x => !priority s x && resettable s capital x)
  let sale := qty (unpaired.filter (fun x => !seasoned s x))
  let loss := qty (unpaired.filter (seasoned s))
  ⟨s.units-n,if capital then sale-(sale-n) else 0,
    if put || !capital then 0 else loss-(loss-n),
    ordered d n (deemed.filter (resettable s capital)) ++ ordered d (n-qty deemed) other⟩

theorem quantity_limits (s : Scope) (d : Date) (capital put closed : Bool) (xs : List Lot) :
    pools s d capital put closed xs = quantities s d capital put closed xs := by
  have sub (a b : Nat) : a-min a b = a-b := by omega
  simp only [pools,quantities,acquisition_order,sub,Inventory.mk.injEq,and_true]
  cases capital <;> cases put <;> simp <;> omega

def inventory (s : Scope) (d : Date) (capital put : Bool) : Option Inventory :=
  if s.position1092b || s.property == .other || !(capital || dealerRule s d) then some {}
  else (candidates s d).map (pools s d capital put true)

noncomputable def periodsDue (s : Scope) (d : Date) (capital put : Bool) :=
  if (capital = true ∨ dealerRule s d = true) ∧ s.property ≠ .other ∧ !s.position1092b then
    (substantial s d).map (quantities s d capital put true)
  else some ({} : Inventory)

theorem period_rules (s : Scope) (d : Date) (capital put : Bool) :
    inventory s d capital put = periodsDue s d capital put := by
  simp only [inventory,periodsDue,match_all,funext (quantity_limits s d capital put true)]
  grind

end TaxLaw.CheckFederalShortPeriods
