import TaxLaw.CouponSplit
namespace TaxLaw.Coupon
open Lean
open California (Date)
structure Assigned where
  income : Nat
  adjustedBasis : Nat
  denominator : Nat
  allocations : List Share
  deriving Repr, ToJson, DecidableEq

def assigned (p : Position) (add gross : Nat) : Assigned :=
  let b := p.priceOrAdjustedBasis + add
  ⟨gross,b,values p.items,allocate b p.date p.items⟩

def reconcile (p : Position) (selling : Bool) :=
  p.date.valid && p.everyLotValuedAndIncluded && values p.items > 0 &&
    decide (p.items.map Lot.key).Nodup && p.items.any Lot.disposed == selling &&
    (!selling || ((p.items.filter (·.kind == .principal)).length == 1 &&
                   p.items.any (·.kind == .coupon)))

def splitBundle (p : Position) (seller : Option Disposing) : Option Assigned :=
  if !reconcile p seller.isSome then none else
  match seller with
  | none => some (assigned p 0 0)
  | some s =>
    if s.discountEarlierIncluded > s.accruedMarketDiscount ||
       s.interestEarlierIncluded > s.accruedWhileHeld ||
       s.unpaidEarlierInBasis > s.unpaidInterest then none
    else some (assigned p (increase s) (included s))

theorem entire_basis (p : Position) (how : Option Disposing) (out : Assigned)
    (ok : splitBundle p how = some out) :
    out.denominator > 0 ∧ (out.allocations.map Share.basisNum).sum =
      out.adjustedBasis*out.denominator ∧
    (∀ s, how = some s → out.income = included s ∧
       out.adjustedBasis = p.priceOrAdjustedBasis+increase s) := by
  have guard : reconcile p how.isSome := by
    cases h : reconcile p how.isSome <;> simp_all [splitBundle]
  have pos : 0 < values p.items := by
    simp only [reconcile,Bool.and_eq_true,decide_eq_true_eq] at guard
    grind
  simp only [splitBundle,guard,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
  cases how with
  | none => cases ok; simp [assigned,conserved,pos]
  | some s =>
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok; simp [assigned,conserved,pos]

-- Powers in §1286(e),(f) and §1.1286-1(b). Actual exercise
-- and the treatment prescribed are separate from authority.
inductive Request where
  | account (substantiallyAllBondsOrPreferred otherwiseUncovered : Bool)
  | period (holderOrStripper distortedIncome : Bool)
  | mortgage (strippedMortgageLoan latestDispositionDeMinimis : Bool)
      (oldAnnualBps strippedAnnualBps : Nat)
  deriving Repr,FromJson,ToJson
inductive Extension where
  | outside | reviewExercise | allowedOnly | referTo1286or305e
  | requireRegulatedIncome | useMarketDiscount
  deriving Repr,DecidableEq,ToJson

def authority : Request → Bool
  | .account assets residual => assets && residual
  | .period party distorted => party && distorted
  | .mortgage target small old newRate => target && (small || old ≤ newRate+100)

def prescription : Request → Extension
  | .account .. => .referTo1286or305e
  | .period .. => .requireRegulatedIncome
  | .mortgage .. => .useMarketDiscount

def extend (q : Request) (exercisedAndApplies : Option Bool) : Extension :=
  if !authority q then .outside else
  match exercisedAndApplies with
  | none => .reviewExercise
  | some false => .allowedOnly
  | some true => prescription q

theorem limited_delegation (q : Request) (f : Option Bool) :
    extend q f = prescription q ↔ authority q ∧ f = some true := by
  cases q <;> simp only [extend,prescription] <;> grind

theorem publication_needed (qualifies small : Bool) (a b : Nat) (f : Option Bool) :
    extend (.mortgage qualifies small a b) f = .useMarketDiscount ↔
      qualifies ∧ (small ∨ a ≤ b+100) ∧ f = some true := by
  simpa [authority,prescription,and_assoc] using limited_delegation (.mortgage qualifies small a b) f
end TaxLaw.Coupon
