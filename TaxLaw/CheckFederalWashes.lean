import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalWashEvents
import TaxLaw.ReviewFederalOrdering

namespace TaxLaw.CheckFederalWashes
open Lean StatutoryCheck

open CheckFederalWashEvents
open ReviewFederal (sortedByKey mergeByKey sorted_by_key_eq)

structure Placement where
  replacementLot : Nat
  units : Nat
  deniedLoss : Nat
  adjustedCostPerUnit : Option Nat
  retirementPurchase : Bool
  deriving Repr, DecidableEq, ToJson

structure Assignment where
  unmatchedUnits : Nat
  placements : List Placement
  inventory : List Replacement
  deriving Repr, DecidableEq, ToJson

def consumed (s : Sale) (request : Nat) (r : Replacement) :=
  if triggers s r then min request r.availableUnits else 0

def assign (s : Sale) (request : Nat) : List Replacement → Assignment
  | [] => ⟨request,[],[]⟩
  | r::rs =>
    let n := consumed s request r
    let next := assign s (request-n) rs
    let here := if n == 0 then [] else
      [⟨r.id,n,n*loss s,newBasis s r,r.holder == .taxpayerIRA⟩]
    ⟨next.unmatchedUnits,here ++ next.placements,
      {r with availableUnits := r.availableUnits-n} :: next.inventory⟩

-- §§1091(b),(c). Preserve the unmatched remainder on whichever
-- side is larger. §1.1091-1(e) consumes a replacement only once.
noncomputable def matchEarliest (s : Sale) (sold : Nat) : List Replacement → Assignment
  | [] => ⟨sold,[],[]⟩
  | r::rs => by
    classical
    let a := r.availableUnits
    let remaining := if statutoryPair s r then (sold-a,a-sold) else (sold,a)
    let later := matchEarliest s remaining.1 rs
    let count := sold-remaining.1
    let matched := if count = 0 then later.placements else
      ⟨r.id,count,loss s*count,prescribedBasis s r,r.holder == .taxpayerIRA⟩ :: later.placements
    exact ⟨later.unmatchedUnits,matched,{r with availableUnits := remaining.2}::later.inventory⟩

theorem matching_order (s : Sale) (sold : Nat) (rs : List Replacement) :
    assign s sold rs = matchEarliest s sold rs := by
  classical
  induction rs generalizing sold with
  | nil => rfl
  | cons r rs ih =>
    simp only [assign,matchEarliest,consumed,ih,same_property_and_window]
    by_cases t : statutoryPair s r
    · have b : s.proceedsPerUnit ≤ s.adjustedBasisPerUnit := by unfold statutoryPair at t; grind
      have a : sold - min sold r.availableUnits = sold - r.availableUnits := by omega
      have c : r.availableUnits - min sold r.availableUnits = r.availableUnits - sold := by omega
      have d : sold - (sold-r.availableUnits) = min sold r.availableUnits := by omega
      simp only [t,↓reduceIte,a,c,d,transfer_basis s r b,beq_iff_eq,Nat.mul_comm]
      split <;> simp
    · simp [t]

theorem quantities_reconcile (s : Sale) (sold : Nat) (rs : List Replacement) :
    let q := assign s sold rs
    let used := (q.placements.map Placement.units).sum
    q.unmatchedUnits + used = sold ∧
    (q.inventory.map Replacement.availableUnits).sum + used = (rs.map Replacement.availableUnits).sum := by
  induction rs generalizing sold with
  | nil => simp [assign]
  | cons r rs ih =>
    have h := ih (sold - consumed s sold r)
    have limits : consumed s sold r ≤ r.availableUnits ∧ consumed s sold r ≤ sold := by
      unfold consumed
      split <;> omega
    simp only [assign,List.map_cons,List.sum_cons] at *
    by_cases b : consumed s sold r = 0 <;> simp [b] at * <;> omega

structure LossReport where
  soldLot : Nat
  placements : List Placement
  lossFreeOf1091 : Nat
  deriving Repr, DecidableEq, ToJson

structure Ledger where
  sales : List LossReport
  unusedReplacements : List Replacement
  deriving Repr, DecidableEq, ToJson

-- A lot denotes a homogeneous tranche. Each sold portion has its
-- own identifier and adjusted basis, including previous wash additions.
-- Disposed shares themselves cannot replace a subsequent disposition.
def finish (f : Sale → Nat → List Replacement → Assignment) :
    List Sale → List Replacement → Ledger
  | [],unused => ⟨[],unused⟩
  | s::rest,available =>
    let m := f s s.units available
    let after := finish f rest (m.inventory.filter (fun r => r.id != s.id))
    ⟨⟨s.id,m.placements,m.unmatchedUnits*loss s⟩ :: after.sales,after.unusedReplacements⟩

structure Transactions where
  sales : List Sale
  replacements : List Replacement
  monetaryUnitsPerCent : Nat
  deriving Repr, ToJson, FromJson

-- If same-day order is unknown, 26 CFR 1.1091-1(b) orders the
-- loss lots by original acquisition. Acquisition ties remain stable.
def priority (ss : List Sale) (s : Sale) :=
  let same := ss.filter (fun t => (referenceDate t).stamp == (referenceDate s).stamp)
  if same.all (fun t => t.sequenceOnDay.isSome) then s.sequenceOnDay.getD 0 else s.acquired.stamp

def compute (t : Transactions) :=
  let losses := sortedByKey (fun s => (referenceDate s).stamp) (sortedByKey (priority t.sales) t.sales)
  finish assign losses (sortedByKey (fun r => r.date.stamp) t.replacements)

noncomputable def statutoryLedger (t : Transactions) :=
  let buys := mergeByKey (fun r => r.date.stamp) t.replacements
  let byLot := mergeByKey (priority t.sales) t.sales
  finish matchEarliest (mergeByKey (fun s => (referenceDate s).stamp) byLot) buys

theorem chronological (t : Transactions) : compute t = statutoryLedger t := by
  have h : assign = matchEarliest := funext fun s => funext fun n => funext (matching_order s n)
  simp only [compute,statutoryLedger,h,sorted_by_key_eq]

def unique (keys : List Nat) := decide keys.Nodup
def usable (t : Transactions) :=
  t.monetaryUnitsPerCent > 0 && t.sales.all Sale.valid && unique (t.sales.map Sale.id) &&
  t.replacements.all (fun r => r.date.valid) && unique (t.replacements.map Replacement.id)

inductive Facts where
  | annual (trades : Transactions)
  | earlierDisallowance (basisSold salePrice newPrice : Nat)
  deriving Repr, ToJson, FromJson

inductive Result where
  | matches (monetaryUnitsPerCent : Nat) (ledger : Ledger)
  | carryBasisCents (amount : Nat)
  deriving Repr, DecidableEq, ToJson

def verify := "Verify the loss, dates, lot uniqueness and monetary scale"

def run : Facts → Outcome Result
  | .annual t => if usable t then .ordinary (.matches t.monetaryUnitsPerCent (compute t)) else .needs verify
  | .earlierDisallowance b v c => if b > v then .special (.carryBasisCents (c+(b-v))) else .needs verify

def law : Facts → Outcome Result → Prop
  | .annual t, y => (usable t = false ∧ y = .needs verify) ∨
      (usable t = true ∧ y = .ordinary (.matches t.monetaryUnitsPerCent (statutoryLedger t)))
  | .earlierDisallowance b v c,y => (v ≥ b ∧ y = .needs verify) ∨
      (v < b ∧ y = .special (.carryBasisCents (((b : Int)+c-v).toNat)))

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  cases x <;> simp only [run,law,chronological] <;> grind

def older : Sale := ⟨70,1,⟨2020,1,4⟩,⟨2025,12,12⟩,none,.securityOrOption,false,true,480,300,12⟩
def buy : Replacement := ⟨40,⟨2026,1,11⟩,.purchase,.taxpayer,false,1,[],15,some 280⟩
def year : Transactions := ⟨[{older with id := 71, acquired := ⟨2024,4,4⟩},older],
  [{buy with id := 41, date := ⟨2026,1,12⟩},buy,
    {buy with holder := .taxpayerIRA, id := 35, date := ⟨2025,11,12⟩, availableUnits := 6}],1⟩

theorem proceeds_order_and_ira :
    (compute year).sales =
      [⟨70,[⟨35,6,1080,none,true⟩,⟨40,6,1080,some 460,false⟩],0⟩,
       ⟨71,[⟨40,9,1620,some 460,false⟩],540⟩] ∧
    ((compute year).unusedReplacements.map Replacement.availableUnits) = [0,0,15] ∧
    triggers {older with side := .redemptionOfMoneyMarketFund} buy = false ∧
    triggers {older with side := .shortOrFuturesToSell ⟨2025,10,10⟩ true true}
      {buy with date := ⟨2025,10,11⟩} = true := by decide +kernel

def wash := rule law run agrees (.annual year)

end TaxLaw.CheckFederalWashes
