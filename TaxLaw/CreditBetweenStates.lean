import TaxLaw.RightsOnElection
namespace TaxLaw.MembersLaw
open Lean
open Reciprocal
open California (Date)

def ownerPaid (p : Payment) : Option Nat := if reasonable p then some (paid p) else none
def creditableType (p : Payment) : Prop :=
  match p.whoPaid with
  | .individual | .partnership => p.taxBase = .netIncome
  | .sCorp unavailable taken => (unavailable ∨ taken) ∧ (p.taxBase = .netIncome ∨ p.taxBase = .grossIncome)

theorem pro_rata_paid (p : Payment) (v : Nat) :
    ownerPaid p = some v ↔ reasonable p ∧
      (creditableType p → v = (p.ownerUnits*p.paidNetOfAllCredits+p.totalUnits/2)/p.totalUnits) ∧
      (¬creditableType p → v = 0) := by
  have t : qualifyingTax p ↔ creditableType p := by
    unfold qualifyingTax creditableType allowedGross
    cases p.whoPaid <;> cases p.taxBase <;> simp
  unfold ownerPaid paid
  rw [←t]
  grind

/-- Statutory reciprocity facts, independently established under the other
    state's law. Limit to the ordinary individual route, no group return. -/
structure Reciprocity where
  otherIsResidenceState : Bool
  otherTaxesCAPersonOnSourcesThere : Bool
  otherCreditsCAPerson : Bool
  otherCreditsOwnResidentsUnconditionally : Bool
  californianUnder17014b : Bool
  caSourcingPlacesItThereTaxedIrrespectiveOfDomicile : Bool
  illegalOrInvalidDiscrimination : Bool
  deriving Repr,ToJson,FromJson

def reciprocal (resident : Bool) (k : Reciprocity) :=
  !k.illegalOrInvalidDiscrimination && (if resident then
    (k.californianUnder17014b || k.caSourcingPlacesItThereTaxedIrrespectiveOfDomicile) && !k.otherCreditsCAPerson
   else k.otherIsResidenceState && (!k.otherTaxesCAPersonOnSourcesThere || k.otherCreditsCAPerson) &&
    !k.otherCreditsOwnResidentsUnconditionally)

def ReciprocalTreatment (resident : Bool) (k : Reciprocity) :=
  ¬k.illegalOrInvalidDiscrimination ∧
    (resident → ¬k.otherCreditsCAPerson ∧
       (k.caSourcingPlacesItThereTaxedIrrespectiveOfDomicile ∨ k.californianUnder17014b)) ∧
    (¬resident → k.otherIsResidenceState ∧
       (k.otherTaxesCAPersonOnSourcesThere → k.otherCreditsCAPerson) ∧
       ¬k.otherCreditsOwnResidentsUnconditionally)

theorem reciprocal_state (resident : Bool) (k : Reciprocity) (b : Bool) :
    some (reciprocal resident k) = some b ↔ (b ↔ ReciprocalTreatment resident k) := by
  cases resident <;> simp only [reciprocal,ReciprocalTreatment,Option.some.injEq] <;> grind

/-- Schedule S line 3 before either credit, with positive line 4 and 9.
    The tax in the other state is the amount net of all its credits. -/
structure Across where
  stateTaxBeforeBoth : Nat
  stateAdjustedIncome : Nat
  overlap : Overlap
  pteAvailable : Nat
  deriving Repr,ToJson,FromJson
structure SplitCredit where
  scheduleSBase : Nat
  reciprocityAndType : Bool
  californiaLimit : Int
  otherLimit : Int
  otherStateUsed : Nat
  pteUsed : Nat
  leftForNextCredit : Nat
  deriving DecidableEq,Repr,ToJson

def enough (x : Across) := x.stateAdjustedIncome > 0 && x.overlap.adjustedIncomeTaxedThere > 0 &&
  recognized x.overlap.authority && reasonable x.overlap.tax
def postSplit (here : Bool) (x : Across) :=
  let a := item x.overlap
  let can := isCovered here x.overlap
  let cap := California.portion x.stateTaxBeforeBoth (California.share a.doubleTaxedHere x.stateAdjustedIncome)
  let tax := California.portion a.taxPaidThere (California.share a.doubleTaxedThere a.otherAGI)
  let other := if can then min x.stateTaxBeforeBoth (min cap tax).toNat else 0
  let used := min (x.stateTaxBeforeBoth-other) x.pteAvailable
  SplitCredit.mk x.stateTaxBeforeBoth can cap tax other used (x.stateTaxBeforeBoth-other-used)
def crossing (here : Bool) (x : Across) := if enough x then some (postSplit here x) else none

def BalancedCredits (here : Bool) (x : Across) (v : SplitCredit) :=
    enough x ∧ v = postSplit here x ∧
    v.otherStateUsed = (if isCovered here x.overlap then min x.stateTaxBeforeBoth
      (California.otherStateCredit (item x.overlap) x.stateTaxBeforeBoth x.stateAdjustedIncome).toNat else 0) ∧
    v.pteUsed = min (x.stateTaxBeforeBoth-v.otherStateUsed) x.pteAvailable ∧
    PteLedger.addForOtherState false 2025 (v.leftForNextCredit+v.otherStateUsed) v.pteUsed = x.stateTaxBeforeBoth

theorem both_limits (here : Bool) (x : Across) (v : SplitCredit) :
    crossing here x = some v ↔ BalancedCredits here x v := by
  by_cases t : enough x
  · simp only [crossing,BalancedCredits,t,↓reduceIte,Option.some.injEq,true_and]
    constructor
    · rintro rfl
      refine ⟨rfl,rfl,rfl,?_⟩
      by_cases u : isCovered here x.overlap <;> simp [postSplit,PteLedger.addForOtherState,u] <;> omega
    · exact fun h => h.1.symm
  · simp [crossing,BalancedCredits,t]

def baseAtTurn (n : Bool) (x : Nat × Nat × Nat) :=
  PteLedger.addForOtherState n x.1 x.2.1 x.2.2
theorem add_actual (n : Bool) (x : Nat × Nat × Nat) (v : Nat) :
    some (baseAtTurn n x) = some v ↔
      v = x.2.1 + (if n ∧ 2026 ≤ x.1 ∨ ¬n ∧ 2022 ≤ x.1 ∧ x.1 ≤ 2026 then x.2.2 else 0) := by
  cases n <;> simp [baseAtTurn,PteLedger.addForOtherState] <;> grind

def overlapping (here : Bool) : Across :=
  ⟨5000,if here then 120000 else 60000,(wages (if here then "NY" else "OR") here 9800).overlap,4500⟩
def exampleReverse : Reciprocity := ⟨true,true,true,false,false,true,false⟩
end TaxLaw.MembersLaw
