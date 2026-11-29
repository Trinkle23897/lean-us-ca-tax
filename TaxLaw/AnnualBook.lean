import TaxLaw.EmployeeAdjustments
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions Personal
-- Each debit is an amount already allowed by the underlying law,
-- before choosing its route under §62. Unique keys and grouping
-- identify a whole person, proceeding or claim, not instalments.
structure Debit where
  federal : Definitions.Line
  applicablePriorCALimits : Nat
  deriving Repr,ToJson,FromJson

def hsaOnly : Cost → Bool
  | .hsa223 => true
  | _ => false
def debit (ca : Bool) (x : Debit) :=
  let allowed := if exception72 x.federal.basis || hsaOnly x.federal.basis then 0 else x.applicablePriorCALimits
  if ca then {x.federal with allowable := allowed} else x.federal
theorem deduction_overrides (x : Debit) :
    (exception72 x.federal.basis ∨ hsaOnly x.federal.basis →
      adjustment (debit true x).allowable x.federal.basis = 0) ∧
    (debit true x).itemKey = x.federal.itemKey := by
  refine ⟨?_,rfl⟩
  have a := (active_bases x.federal.basis 0).2.2
  simp [debit]; grind

structure Book where
  taxpayer : Input
  items : List Portion
  deductions : List Debit
  categoryAndSignRecipientAndIndividualAmountsReviewed : Bool
  fullIncomeAndUniqueAggregatedCostUnits : Bool
  deriving Repr,ToJson,FromJson

structure Account where
  gross : Nat
  aboveLine : Nat
  statutorySlots : List (Nat × Int)
  adjustedGross : Int
  deriving Repr,ToJson,DecidableEq

def account (ca : Bool) (b : Book) : Option Account := do
  let gross ← receiptBook b.items ca
  let ds := b.deductions.map (debit ca)
  let net ← adjusted gross ds
  let slots := entries62.map (fun i => (i,amountsBy62 ds i))
  return ⟨gross,deductions62 ds,slots,net⟩

theorem account_verified (ca : Bool) (b : Book) (q : Account) (ok : account ca b = some q) :
    receiptBook b.items ca = some q.gross ∧
    q.adjustedGross + q.aboveLine = q.gross ∧
    (q.statutorySlots.map Prod.snd).sum = q.aboveLine ∧
    (∀ p ∈ q.statutorySlots, p.1 ∈ inactive → p.2 = 0) := by
  unfold account at ok
  cases a : receiptBook b.items ca <;> simp only [a,Bind.bind,Option.bind] at ok <;> try contradiction
  rename_i n
  unfold adjusted at ok
  split at ok <;> try contradiction
  rw [←Option.some.inj ok]
  dsimp only
  refine ⟨rfl,?_,?_,?_⟩
  · unfold deductions62; grind
  · simpa [Function.comp_def] using full_amount (b.deductions.map (debit ca))
  · intro p hi bad
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
    exact deleted_columns _ _ bad

def artist (l : Definitions.Line) :=
  match l.basis with | .performingArts p => some p | _ => none
def agreesWithReturn (b : Book) (n : Nat) :=
  let ds := b.deductions.map Debit.federal
  let beforeArts := (n:Int)-deductions62 (ds.filter (fun x => (artist x).isNone))
  ds.all (fun line => (artist line).all (fun person =>
    beforeArts == person.jointAGIWithoutThisCategory &&
    person.joint6013 == (b.taxpayer.base.household.filing == .mfj)))
end TaxLaw.OrdinaryBase
