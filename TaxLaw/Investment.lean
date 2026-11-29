import California.SpecialIncome
import TaxCode.Individual.A.AGI

namespace TaxLaw.Investment
open TaxCode.Individual Lean

/-! IRC §1411 and the 2025 Form 8960. Enter each amount once, after
    chapter 1 exclusions, carryovers and applicable loss limits.
    Material participation, valuation, sourcing and deduction allocation
    require independent determinations. The primary method for eligible
    passthrough sales assumes the same basis and immediate recognition. -/
inductive Source where
  | investment | workingCapital | activeOrdinary | passive469 | trading475
  deriving DecidableEq, Repr, ToJson, FromJson
inductive Portfolio where
  | interest | dividend | annuity | royalty | rent
  deriving Repr, ToJson, FromJson
inductive Plan where
  | s401a | s403a | s403b | s408 | s408A | s457b
  deriving Repr, ToJson, FromJson

inductive Item where
  | receipt (kind : Portfolio) (amount : Nat) (source : Source)
  | business (other : Nat) (source : Source)
  | disposition (recognized : Int) (property : Source)
  | activeInterest (recognized deemed1411Share : Int)
  | distribution (plan : Plan) (amount : Nat)
  deriving Repr, ToJson, FromJson

structure Entry where
  item : Item
  taxed1401b : Bool := false
  deriving Repr, ToJson, FromJson

/-- The deemed share is the gain/loss allocable to the transferor on
    a sale of §1411 property at FMV immediately before the disposition. -/
def lookThrough (gain share : Int) :=
  if gain ≥ 0 then min gain (max 0 share) else max gain (min 0 share)

theorem limit_signed (g s : Int) :
    min 0 g ≤ lookThrough g s ∧ lookThrough g s ≤ max 0 g ∧
    min 0 s ≤ lookThrough g s ∧ lookThrough g s ≤ max 0 s := by
  unfold lookThrough; split <;> omega

def includible : Item → Int
  | .receipt _ n k => if k = .activeOrdinary then 0 else n
  | .business n k => if k = .passive469 ∨ k = .trading475 then n else 0
  | .disposition g k => if k = .activeOrdinary then 0 else g
  | .activeInterest g s => lookThrough g s
  | .distribution _ _ => 0

def income (e : Entry) : Int := if e.taxed1401b then 0 else includible e.item

theorem exclusions (i : Item) (r : Plan) (v : Nat) (b : Bool) :
    income ⟨i,true⟩ = 0 ∧ income ⟨.distribution r v,b⟩ = 0 := by
  simp [income, includible]

theorem working_capital (k : Portfolio) (n : Nat) :
    income ⟨.receipt k n .workingCapital,false⟩ = n ∧
    income ⟨.receipt k n .activeOrdinary,false⟩ = 0 := by simp [income,includible]

structure Ledger where
  entries : List Entry
  allowedAllocable : Nat
  deriving Repr, ToJson, FromJson

def net (l : Ledger) : Nat :=
  ((l.entries.map income).sum - l.allowedAllocable).toNat

/-- For ordinary 1040s, these three columns must reconcile with the federal
    return after all stock events. Other receipts must already be reported
    in the underlying return. This ledger does not add anything to AGI. -/
def anchors : Item → Int × Int × Int
  | .receipt .interest n _ => (n,0,0)
  | .receipt .dividend n _ => (0,n,0)
  | .disposition n _ | .activeInterest n _ => (0,0,n)
  | _ => (0,0,0)

def totals (l : Ledger) :=
  l.entries.foldl (fun (t : Int × Int × Int) e =>
    let (i,d,g) := anchors e.item
    (t.1 + i, t.2.1 + d, t.2.2 + g)) (0,0,0)

def validate (l : Ledger) (h : Household) (other : Int) : Except String Unit :=
  if other = 0 ∧ totals l = (h.taxableInterest, h.ordinaryDividends, A.capitalGainLine h)
    then .ok () else .error "Form 8960 must reconcile to interest, dividends and allowed capital gains with no otherInvestmentNet."

theorem reconcile (l : Ledger) (h : Household) (other : Int)
    (ok : validate l h other = .ok ()) :
    other = 0 ∧ totals l = (h.taxableInterest, h.ordinaryDividends, A.capitalGainLine h) := by
  unfold validate at ok; split at ok <;> simp_all

/-- Ordinary domestic estate/trust. Reduction is the portion of net
    investment income deductible in computing undistributed NII.
    Nonresident status refers to a federal nonresident alien without a
    residency election. It is independent of California residence. -/
inductive Subject where
  | filer (filing : Filing) (agi : Int) (excluded911a1 disallowed911d6 : Nat)
  | estate (agi67e : Int) (reduction : Nat)
  | trust (agi67e : Int) (reduction : Nat) (allCharitable : Bool)
  | nonresidentAlien | other
  deriving DecidableEq, Repr, ToJson, FromJson

def exempt : Subject → Bool
  | .nonresidentAlien => true
  | .trust _ _ c => c
  | _ => false

def adjusted (agi : Int) (excluded denied : Nat) := agi + (excluded - denied : Nat)

def base (s : Subject) (nii : Nat) : Nat :=
  match s with
  | .filer f agi foreign d => min nii (adjusted agi foreign d - A.niitThreshold f).toNat
  | .estate agi reduction | .trust agi reduction _ => min (nii-reduction) (agi-15650).toNat
  | _ => 0

def dollars (n : Nat) := roundDollar (38 * n) 1000

def due (s : Subject) (nii : Nat) :=
  if exempt s then 0 else dollars (base s nii)

theorem fiduciary (agi : Int) (reduction n : Nat) :
    due (.estate agi reduction) n = due (.trust agi reduction false) n ∧
    (agi ≤ 15650 ∨ n ≤ reduction → due (.estate agi reduction) n = 0) ∧
    due (.trust agi reduction true) n = 0 := by
  refine ⟨rfl, ?_, rfl⟩
  intro h
  have z : min (n-reduction) (agi-15650).toNat = 0 := by omega
  simp [due, exempt, base, z, dollars, roundDollar]

theorem thresholds :
    A.niitThreshold .mfj = 250000 ∧ A.niitThreshold .qss = 250000 ∧
    A.niitThreshold .mfs = 125000 ∧ A.niitThreshold .hoh = 200000 ∧
    A.niitThreshold .single = 200000 := by decide +kernel

end TaxLaw.Investment
