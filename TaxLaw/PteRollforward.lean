import TaxLaw.PteBalances
namespace TaxLaw.PteLedger
open Lean
open Quoted
structure Status where
  amountsEligibleAndPriorUseReconciled : Bool
  calendarOwnerYearsAndNoOverrideOrDisregardedCap : Bool
  lastYearFiscalBridgeIfClaimed : Option Bool
  deriving FromJson,ToJson,Repr

def yearsAllowed (s : Status) (c : Lot) :=
  let last := StateOwner.lastYear c.newerProvision
  c.firstOwnerYear ≥ (if c.newerProvision then 2026 else 2021) &&
    (c.firstOwnerYear ≤ last ||
      (c.firstOwnerYear == last+1 && s.lastYearFiscalBridgeIfClaimed == some true))

def verified (s : Status) (year : Nat) (cs : List Lot) :=
  2025 ≤ year && year ≤ 2036 && s.amountsEligibleAndPriorUseReconciled &&
    s.calendarOwnerYearsAndNoOverrideOrDisregardedCap && cs.length ≤ 12 &&
    cs.all (fun c => yearsAllowed s c && c.firstOwnerYear ≤ year) &&
    decide (cs.Pairwise (fun l r => precedes l r = true))

structure Window where
  status : Status
  ownerYear : Nat
  taxAtTurn : Nat
  lots : List Lot
  deriving FromJson, ToJson, Repr

def survives (m : Movement) := {m.start with available := m.toNext}

structure Statement where
  ownerYear : Nat
  taxAtTurn : Nat
  openingAndNew : Nat
  eligibleAmount : Nat
  applied : Nat
  lapsed : Nat
  netRemaining : Nat
  movements : List Movement
  carry : List Lot
  deriving DecidableEq,ToJson,Repr

def statement (q : Window) : Statement :=
  let ds := draws q.ownerYear q.taxAtTurn q.lots
  let use := total Movement.used ds
  let forward := ds.map survives
  ⟨q.ownerYear,q.taxAtTurn,total Lot.available q.lots,total (available q.ownerYear) q.lots,
    use,total Movement.lapsed ds,q.taxAtTurn-use,ds,forward⟩

theorem closing (q : Window) :
    let r := statement q
    r.applied = min q.taxAtTurn r.eligibleAmount ∧ r.netRemaining+r.applied = q.taxAtTurn ∧
    r.applied+r.lapsed+total Lot.available r.carry = r.openingAndNew := by
  have moved (ms : List Movement) : total Lot.available (ms.map survives) = total Movement.toNext ms := by
    simp only [total,List.map_map]; rfl
  simp only [statement,moved]
  have g := credit_ledger q.ownerYear q.taxAtTurn q.lots
  dsimp only at g
  omega

def forward (q : Window) : Except String Statement :=
  if verified q.status q.ownerYear q.lots then .ok (statement q)
  else .error "Review years, fiscal source, credit eligibility, overrides, SMLLC cap or vintage order"

theorem valid_carry (q : Window) (r : Statement) (ok : forward q = .ok r) :
    (∀ c ∈ q.lots, yearsAllowed q.status c ∧ c.firstOwnerYear ≤ q.ownerYear) ∧
    q.lots.Pairwise (fun l next => precedes l next = true) ∧
    r.applied ≤ q.taxAtTurn ∧ r.applied+r.lapsed+total Lot.available r.carry = r.openingAndNew := by
  unfold forward at ok; split at ok <;> try contradiction
  rename_i t
  cases ok
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at t
  have g := closing q
  exact ⟨t.1.2,t.2,by dsimp only at g; omega,g.2.2⟩

theorem unknown_bridge (s : Status) (h : s.lastYearFiscalBridgeIfClaimed ≠ some true) (a b : Nat) :
    yearsAllowed s ⟨false,2026,a⟩ = false ∧ yearsAllowed s ⟨true,2031,b⟩ = false := by
  simp [yearsAllowed,StateOwner.lastYear,h]
end TaxLaw.PteLedger
