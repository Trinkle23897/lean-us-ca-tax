import TaxLaw.TransferBounds
namespace TaxLaw.Conditional
open Lean
open Quoted Replacement California
set_option maxRecDepth 20000

structure Loss where
  fullCashBefore : Nat
  physical : Nat
  distinctValueLostFromDisasterAccess : Nat
  accessPermanentlyRestricted : Bool
  deriving Repr, FromJson, ToJson

def loss (x : Loss) :=
  x.physical + if x.accessPermanentlyRestricted then x.distinctValueLostFromDisasterAccess else 0

def damage (proclaimed : Bool) (land improvements : Loss) : Realty.Damage :=
  ⟨proclaimed,loss land,land.fullCashBefore,loss improvements,improvements.fullCashBefore⟩

theorem one_half (p : Bool) (l b : Loss) :
    let half := 2*loss l > l.fullCashBefore || 2*loss b > b.fullCashBefore
    interpret (.implication lostHalf) (some true) (given half) = implied half ∧
    (Realty.victim (damage p l b) ↔ p ∧ half) ∧
    (l.accessPermanentlyRestricted = false → loss l = l.physical) ∧
    (b.accessPermanentlyRestricted → loss b = b.physical+b.distinctValueLostFromDisasterAccess) := by
  refine ⟨consequences lostHalf (by decide) _,?_,?_,?_⟩
  · simp [Realty.victim,damage]
  · intro h; simp [loss,h]
  · intro h; simp [loss,h]

-- §69(c)(2)(A) does not state the converse. For different
-- restrictions the assessor must determine the function.
inductive FunctionTest where
  | similarGovernmentRestrictions
  | differentRestrictionsAssessorDecided (alsoSimilar : Bool)
  deriving Repr, DecidableEq, FromJson, ToJson

def functionsMatch : FunctionTest → Bool
  | .similarGovernmentRestrictions => true
  | .differentRestrictionsAssessorDecided ok => ok

structure Lot where
  value : Nat
  sameMannerOfUse : Bool
  functional : FunctionTest
  deriving Repr, FromJson, ToJson

def matchesUse (a : Lot) := a.sameMannerOfUse && functionsMatch a.functional
def wholeComparable (a : Lot) (priorCash : Nat) :=
  matchesUse a && 100*a.value ≤ 120*priorCash

theorem statutory_similarity (a : Lot) (priorCash : Nat) :
    let z := a.functional == .similarGovernmentRestrictions
    let q := wholeComparable a priorCash
    interpret (.implication zoned) (some true) (given z) = implied z ∧
    interpret (.implication equalUse) (some true) (given q) = implied q ∧
    (z → functionsMatch a.functional) ∧
    (q ↔ functionsMatch a.functional ∧ a.sameMannerOfUse ∧ 100*a.value ≤ 120*priorCash) := by
  refine ⟨consequences zoned (by decide) _, consequences equalUse (by decide) _,?_,?_⟩
  · cases a.functional <;> simp [functionsMatch]
  · simp [wholeComparable,matchesUse]; grind

def matchingValue (lots : List Lot) := ((lots.filter matchesUse).map Lot.value).sum
def otherValue (lots : List Lot) := ((lots.filter fun a => !matchesUse a).map Lot.value).sum

-- One cap on the entire replacement property. Do not allow
-- 120 percent of the former property's value per portion.
def similarCents (lots : List Lot) (f : Nat) := min (100*matchingValue lots) (120*f)
def newlyValuedCents (lots : List Lot) (f : Nat) :=
  100*otherValue lots + (100*matchingValue lots - 120*f)

theorem allocation (lots : List Lot) (f : Nat) :
    similarCents lots f ≤ 120*f ∧
      similarCents lots f + newlyValuedCents lots f = 100*(lots.map Lot.value).sum := by
  have h : matchingValue lots + otherValue lots = (lots.map Lot.value).sum := by
    unfold matchingValue otherValue
    induction lots with
    | nil => rfl
    | cons a ls ih => cases k : matchesUse a <;> simp [k] <;> omega
  unfold similarCents newlyValuedCents
  omega
end TaxLaw.Conditional
