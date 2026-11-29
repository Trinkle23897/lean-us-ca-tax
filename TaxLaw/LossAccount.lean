import TaxLaw.LegacyDisaster

namespace TaxLaw.Loss
open Lean

/-- Remaining *after* carryback, ownership, entity allocation,
    absorption, filing-status splits and prior tax years. Ordinary
    vintages only. Protected California NOLs exclude separate 5+10
    accounts. No REIT, non-life insurance, or pre-1987 AMT. -/
structure Lot where
  year : Nat
  remaining : Nat
  protectedCA : Bool := false
  denied2008 : Bool := false
  denied2020 : Bool := false
  reachedIn2024 : Nat := 0
  deriving Repr, ToJson, FromJson, DecidableEq

def validLot (ca : Bool) (l : Lot) :=
  l.remaining > 0 && l.year < 2025 &&
    if ca then
      l.year ≥ 2008 && (!l.denied2008 || l.year ≤ 2010) &&
      (!l.denied2020 || l.year ≤ 2020) &&
      l.reachedIn2024 ≤ l.remaining && (l.reachedIn2024 == 0 || l.year < 2024) &&
      (!l.protectedCA || (!l.denied2008 && !l.denied2020 && l.reachedIn2024 == 0))
    else
      l.year ≥ 2005 && !l.protectedCA && !l.denied2008 && !l.denied2020 && l.reachedIn2024 == 0

def validLedger (ca : Bool) (ls : List Lot) :=
  ls.all (validLot ca) && decide (ls.Pairwise (fun a b => a.year < b.year))

structure Debit where
  year : Nat
  wasProtected : Bool
  absorbed : Nat
  deniedThisYear : Nat
  extendsThisPause : Nat
  lastEligibleYear : Option Nat
  expired : Nat
  left : Nat
  deriving Repr, ToJson, DecidableEq

def withoutPause (l : Lot) (capacity : Nat) := min (l.remaining-l.reachedIn2024) capacity

/-- Compare actual consumption to the chronological amount that could
    have been absorbed absent the suspension. Extend an affected vintage
    once, including when partly denied. Never add the extension every year. -/
def entry (ca suspend : Bool) (room hypothetical : Nat) (l : Lot) : Debit :=
  let frozen := ca && suspend && !l.protectedCA
  let actual := if frozen then 0 else min l.remaining room
  let denied := if frozen then withoutPause l hypothetical else 0
  let more := if ca then Corp.extensionYears l.year (l.reachedIn2024+denied > 0) else 0
  let last := if ca then
    some (l.year+20+historical l.year false l.denied2008 l.denied2020+more)
    else oldLimit l.year false
  let rem := l.remaining-actual
  let expires := if last == some 2025 then rem else 0
  ⟨l.year,l.protectedCA,actual,denied,more,last,expires,rem-expires⟩

theorem vintage_balanced (ca s : Bool) (amt relaxed : Nat) (l : Lot) :
    let e := entry ca s amt relaxed l
    e.absorbed+e.left+e.expired = l.remaining ∧
      e.absorbed ≤ amt ∧ e.deniedThisYear ≤ l.remaining-l.reachedIn2024 ∧
      (e.lastEligibleYear = some 2025 → e.left = 0) := by
  simp only [entry,withoutPause]; grind

theorem denied_only_once (l : Lot) (amt relaxed : Nat) (ordinary : l.protectedCA = false) :
    let e := entry true true amt relaxed l
    e.absorbed = 0 ∧
    (l.reachedIn2024 = 0 → relaxed = 0 → e.extendsThisPause = 0) ∧
    (l.reachedIn2024 > 0 → e.extendsThisPause = Corp.extensionYears l.year true) := by
  simp [entry,ordinary,withoutPause,Corp.extensionYears]; grind

def waterfall (ca suspend : Bool) (room hypothetical : Nat) : List Lot → List Debit
  | [] => []
  | a::ls =>
    let this := entry ca suspend room hypothetical a
    this :: waterfall ca suspend (room-this.absorbed)
      (hypothetical-withoutPause a hypothetical) ls

def balance (ls : List Lot) := (ls.map Lot.remaining).sum

def debited (ls : List Debit) := (ls.map Debit.absorbed).sum

theorem total_use (ca s : Bool) (room ideal : Nat) (ls : List Lot) :
    debited (waterfall ca s room ideal ls) =
      min room (balance (ls.filter (fun a => !(ca && s && !a.protectedCA)))) := by
  induction ls generalizing room ideal with
  | nil => simp [debited,balance,waterfall]
  | cons l tail rec =>
    simp only [waterfall,debited,List.map_cons,List.sum_cons]
    unfold debited at rec
    rw [rec]
    let disabled := ca && s && !l.protectedCA
    have eqn : (entry ca s room ideal l).absorbed = (if disabled then 0 else min l.remaining room) := rfl
    rw [eqn]
    simp only [balance,List.filter_cons]
    unfold disabled
    cases ca && s && !l.protectedCA <;> simp <;> omega

structure LedgerResult where
  before : Int
  canDeduct : Nat
  use : List Debit
  deriving Repr, ToJson, DecidableEq

def old (ls : List Lot) := balance (ls.filter (fun l => l.year < 2018))

/-- Common simplified MTI case with unchanged per-vintage non-NOL
    modifications. US regular can claim old balances exceeding taxable
    income. The balance consumed is still measured by modified income. -/
def regular (base : Int) (lots : List Lot) : LedgerResult :=
  let take := deductibleUS 2025 false base.toNat (old lots) (balance lots-old lots)
  let used := absorbedUS 2025 base base.toNat (old lots)
  ⟨base,take,waterfall false false used used lots⟩

def altUS (taxBase amti : Int) (lots : List Lot) : LedgerResult :=
  let take := alternative amti.toNat
    (deductibleUS 2025 false taxBase.toNat (old lots) (balance lots-old lots)) 0
  ⟨amti,take,waterfall false false take take lots⟩

def residentCA (base : Int) (minimumTax suspend : Bool) (lots : List Lot) : LedgerResult :=
  let room := if minimumTax then (9*base.toNat+5)/10 else base.toNat
  let r := waterfall true suspend room room lots
  ⟨base,debited r,r⟩

theorem state_escape (b : Int) (ls : List Lot) :
    (residentCA b false true ls).canDeduct =
      min b.toNat (balance (ls.filter Lot.protectedCA)) := by
  simp [residentCA,total_use]

theorem full_old_carry (b : Int) (ls : List Lot) (enough : b.toNat ≤ old ls) :
    (regular b ls).canDeduct = old ls ∧ debited (regular b ls).use = b.toNat := by
  have sub : old ls ≤ balance ls := by
    clear enough
    unfold old balance
    induction ls with
    | nil => simp
    | cons a rest ih => by_cases h : a.year < 2018 <;> simp [h] <;> omega
  have all : (ls.filter (fun _ => true)) = ls := by simp
  simp [all,regular,absorbedUS,deductibleUS,Corp.eighty,Nat.sub_eq_zero_of_le enough,total_use]
  omega

end TaxLaw.Loss
