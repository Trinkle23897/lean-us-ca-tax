import TaxLaw.BasisChanges

/-! Year-end attribute reductions after tax determination. Work in
    exact units. A CA loss dollar consumes 111 units and a CA credit
    dollar consumes 1000. 11.1 cents is *not* exactly 1/9 dollar. -/
namespace TaxLaw.Cancellation
open Lean SourceReading

def unit (state : Bool) := if state then 111 else 1
def creditUnit (state : Bool) := if state then 1000 else 3

inductive Kind
  | electBasis | nol | business | minimum | capital | basis | passiveLoss | passiveCredit | foreign
  deriving Repr, DecidableEq, ToJson

def denominator (state : Bool) : Kind → Nat
  | .business | .minimum | .passiveCredit | .foreign => creditUnit state
  | _ => unit state

/-- Values computed **after** the current year's tax. NOL and capital
    loss entries start with the current year, then oldest to newest.
    Federal business credits follow usage order. State credits share
    the reduction pro rata. Simultaneous §469 losses and credits need
    separate coordination. -/
structure Attributes where
  depreciableBasisElection : Nat := 0
  nol : List Nat := []
  business : List Nat := []
  minimum : Nat := 0
  capital : List Nat := []
  eligibleBasisAfterElection : Nat := 0
  passiveLoss : Nat := 0
  passiveCredit : Nat := 0
  foreign : Nat := 0
  deriving Repr, ToJson, FromJson

structure Bucket where
  category : Kind
  dollars : Nat
  deriving Repr, DecidableEq, ToJson

def priority (state : Bool) (x : Attributes) : List Bucket :=
  [⟨.electBasis,x.depreciableBasisElection⟩] ++
  x.nol.map (Bucket.mk .nol) ++
  (if state then [⟨.business,x.business.sum⟩] else x.business.map (Bucket.mk .business)) ++
  [⟨.minimum,x.minimum⟩] ++ x.capital.map (Bucket.mk .capital) ++
  [⟨.basis,x.eligibleBasisAfterElection⟩,⟨.passiveLoss,x.passiveLoss⟩,⟨.passiveCredit,x.passiveCredit⟩] ++
  (if state then [] else [⟨.foreign,x.foreign⟩])

structure Reduced where
  opening : Bucket
  consumed : Nat
  /-- Attribute reduction in dollars = consumed / denominator. -/
  denominator : Nat
  deriving Repr, DecidableEq, ToJson

structure Ledger where
  unusedExclusionUnits : Nat
  reductions : List Reduced
  deriving Repr, DecidableEq, ToJson

def walk (state : Bool) (available : Nat) : List Bucket → Ledger
  | [] => ⟨available,[]⟩
  | x :: xs =>
    let d := denominator state x.category
    let used := min available (d*x.dollars)
    let more := walk state (available-used) xs
    ⟨more.unusedExclusionUnits,⟨x,used,d⟩ :: more.reductions⟩

def consumed (r : Ledger) := (r.reductions.map Reduced.consumed).sum

theorem balanced (state : Bool) (amount : Nat) (xs : List Bucket) :
    let r := walk state amount xs
    r.unusedExclusionUnits + consumed r = amount := by
  induction xs generalizing amount with
  | nil => simp [walk,consumed]
  | cons x xs ih =>
    have h := ih (amount - min amount (denominator state x.category*x.dollars))
    simp only [consumed,walk,List.map_cons,List.sum_cons] at *
    omega

def reduce (state : Bool) (excluded : Nat) (x : Attributes) :=
  walk state (excluded*unit state) (priority state x)

def creditUsed (r : Ledger) :=
  ((r.reductions.filter (fun x => x.opening.category == .business)).map Reduced.consumed).sum

structure Allocation where
  commonDenominator : Nat
  numerators : List Nat
  deriving Repr, DecidableEq, ToJson

def proRata (usedUnits : Nat) (credits : List Nat) : Allocation :=
  ⟨1000*max 1 credits.sum,credits.map (fun a => usedUnits*a)⟩

theorem proportional (used : Nat) (xs : List Nat) :
    (proRata used xs).numerators.sum = used*xs.sum := by
  induction xs with
  | nil => simp [proRata]
  | cons x xs ih =>
    simp only [proRata,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

/-- §108(g) uses a separate statutory *integer* factor even
    though the state reduction rate is 111/1000 in §108(b). -/
def farmLimit (state : Bool) (after : Attributes) (qualifiedBasis : Nat) :=
  after.nol.sum + after.capital.sum + after.passiveLoss + qualifiedBasis +
    (if state then 9 else 3) * (after.business.sum + after.minimum + after.passiveCredit +
      (if state then 0 else after.foreign))

structure BasisFacts where
  totalAfter : Nat
  liabilitiesAfter : Nat
  eligibleDepreciable : Nat
  eligibleUnderRegulations : Nat
  deriving Repr, ToJson, FromJson

def established (n : Nat) (x : Attributes) (p : BasisFacts)
    (kind : Disposition.DischargeKind) :=
  let election := x.depreciableBasisElection
  let cap := Disposition.debtLimit
    ⟨kind,.attributes,p.totalAfter,p.totalAfter-election,p.liabilitiesAfter,
      p.eligibleUnderRegulations-election⟩
  decide (election ≤ n ∧ election ≤ p.eligibleDepreciable ∧
    p.eligibleDepreciable ≤ p.eligibleUnderRegulations ∧ p.eligibleUnderRegulations ≤ p.totalAfter ∧
    x.eligibleBasisAfterElection = cap ∧ (x.passiveLoss = 0 ∨ x.passiveCredit = 0))

theorem separate_multipliers :
    let x : Attributes := {business := [100,900],foreign := 100}
    creditUsed (reduce true 3000 x) = 333000 ∧ creditUsed (reduce false 3000 x) = 3000 ∧
    farmLimit true x 0 = 9000 ∧ farmLimit false x 0 = 3300 := by decide +kernel

end TaxLaw.Cancellation
