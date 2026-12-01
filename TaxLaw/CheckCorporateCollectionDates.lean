import TaxLaw.CheckCorporatePredecessor

namespace TaxLaw.CheckCorporate.CollectionDates
open Lean StatutoryCheck
open California (Date)

inductive Kind where
  | part7_5 | personalTax | otherPart10 | part11 | part32 | part10_2 | amounts19722 | premiumSubsidy
  | delinquency10878 | referred19280 | referred19291 | part10_8
  deriving Repr, ToJson, FromJson, DecidableEq

def rank : Kind → Nat
  | .delinquency10878 => 2
  | .referred19280 => 3
  | .referred19291 => 4
  | .part10_8 => 5
  | _ => 1

structure Debt where
  category : Kind
  centsDue : Nat
  deriving Repr, ToJson, FromJson

structure Payment where
  collected : Date
  collectedCents : Nat
  debtsBeingCollected : List Debt
  voluntary : Bool
  designatedIndex : Option Nat
  deriving Repr, ToJson, FromJson

def total (q : Payment) (k : Nat) :=
  ((q.debtsBeingCollected.filter (fun d => rank d.category == k)).map Debt.centsDue).sum

def canDirect (q : Payment) :=
  q.voluntary && q.designatedIndex.any (fun i =>
    q.debtsBeingCollected[i]?.any (fun d => d.category == .amounts19722 || d.category == .personalTax))

def Directed (q : Payment) :=
  q.voluntary ∧ ∃ i d, q.designatedIndex = some i ∧ q.debtsBeingCollected[i]? = some d ∧
    d.category ∈ [Kind.personalTax,.amounts19722]

theorem payment_direction (q : Payment) : canDirect q ↔ Directed q := by
  cases h : q.designatedIndex with
  | none => simp [canDirect,Directed,h]
  | some i =>
    cases k : q.debtsBeingCollected[i]? <;> simp [canDirect,Directed,h,k] <;> grind

/-- Report by rank. Section 19533 supplies no ordering among two debts of equal rank. -/
def waterfall : List Nat → Nat → List Nat
  | [],_ => []
  | n::ns,p => min p n :: waterfall ns (p-n)

def Priority : List Nat → Nat → List Nat → Prop
  | [],_,[] => True
  | n::ns,p,a::rest => a ≤ n ∧ a ≤ p ∧ (a < n → a = p) ∧ Priority ns (p-a) rest
  | _,_,_ => False

theorem each_rank (ns : List Nat) (p : Nat) (v : List Nat) :
    waterfall ns p = v ↔ Priority ns p v := by
  induction ns generalizing p v with
  | nil => cases v <;> simp [waterfall,Priority]
  | cons n ns ih =>
    cases v <;> simp [waterfall,Priority,←ih]
    grind

theorem spent (ns : List Nat) (p : Nat) : (waterfall ns p).sum = min ns.sum p := by
  induction ns generalizing p with
  | nil => simp [waterfall]
  | cons n ns ih => simp [waterfall,ih]; omega

inductive Applied where
  | asDirected (debtIndex cents : Nat)
  | aggregatesInOrder (cents : List Nat)
  deriving Repr, ToJson, DecidableEq

def levels (q : Payment) :=
  let four := [total q 1,total q 2,total q 3,total q 4]
  if q.collected.stamp < 20260629 then four else four ++ [total q 5]

def distribute (q : Payment) :=
  if canDirect q then Applied.asDirected (q.designatedIndex.getD 0) q.collectedCents
  else .aggregatesInOrder (waterfall (levels q) q.collectedCents)

def Allocated (q : Payment) : Applied → Prop
  | .asDirected i n => Directed q ∧ some i = q.designatedIndex ∧ n = q.collectedCents
  | .aggregatesInOrder xs => ¬Directed q ∧ Priority (levels q) q.collectedCents xs ∧
      xs.sum = min (levels q).sum q.collectedCents

theorem allocation (q : Payment) (v : Applied) : distribute q = v ↔ Allocated q v := by
  have direction := payment_direction q
  have tally := spent (levels q) q.collectedCents
  cases v <;> simp [distribute,Allocated,←each_rank,Directed] at * <;> grind

def records (q : Payment) :=
  q.collected.valid && 20250101 ≤ q.collected.stamp && q.collected.stamp < 20270101 &&
  q.debtsBeingCollected.all (fun d => 0 < d.centsDue) &&
  q.designatedIndex.all (· < q.debtsBeingCollected.length) &&
  (20260629 ≤ q.collected.stamp || total q 5 == 0)

def insufficient (q : Payment) :=
  1 < q.debtsBeingCollected.length && q.collectedCents < (levels q).sum

def missing := "核实 FTB 2025–26 年收款日、待收各债和自愿指定的对象，§22000 债务另核发生日"
def collect (q : Payment) :=
  requireFacts (records q) missing
    (assess (insufficient q || canDirect q) (canDirect q) (distribute q))

def Law (q : Payment) (y : Outcome Applied) :=
  Supported (records q) missing
    (Determination (Directed q ∨ (2 ≤ q.debtsBeingCollected.length ∧ q.collectedCents < (levels q).sum))
      (Directed q) (Allocated q) y) y

theorem collection_order (q : Payment) (y : Outcome Applied) : collect q = y ↔ Law q y := by
  apply supported Iff.rfl
  exact determines (by simp [insufficient,←payment_direction]; grind)
    (payment_direction q) (allocation q) y

def arrears : Payment :=
  ⟨⟨2025,12,20⟩,24000,[⟨.delinquency10878,17000⟩,⟨.personalTax,18000⟩,⟨.referred19280,51000⟩],false,none⟩
def priorities := rule Law collect collection_order arrears

theorem designation_and_new_rank :
    collect arrears = .ordinary (.aggregatesInOrder [18000,6000,0,0]) ∧
    collect {arrears with voluntary := true, designatedIndex := some 1, collectedCents := 10000}
      = .special (.asDirected 1 10000) ∧
    collect {arrears with collected := ⟨2026,6,29⟩, collectedCents := 90000,
                          debtsBeingCollected := ⟨.part10_8,50000⟩ :: arrears.debtsBeingCollected}
      = .ordinary (.aggregatesInOrder [18000,17000,51000,0,4000]) := by decide +kernel
end TaxLaw.CheckCorporate.CollectionDates
