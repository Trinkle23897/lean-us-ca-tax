import TaxLaw.CheckCaliforniaDisability

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California

inductive FeeTribunal where
  | ota | stateBoard | department | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Tribunal on appeal. A direct reimbursement claim following a CDTFA
    hearing is separately recognized in the departmental programs. -/
def hearsExpenses (p : Account) : FeeTribunal :=
  if p == .privateRail || p == .alcohol then .stateBoard else .ota

inductive LitigatedAct where
  | determination (notice : Int)
  | proposedDeficiency (notice : Int)
  | jeopardy (day : Int)
  | refund (claim : Int) (denial : Option Int)
  deriving Repr, ToJson, FromJson

def expenseTrigger (p : Account) (tribunalLimit : Bool) : LitigatedAct → Option Int
  | .determination t => if p == .income then none else some t
  | .proposedDeficiency t => if p == .income then some t else none
  | .jeopardy t => some t
  | .refund t denied =>
    let needsDenial := p == .income || p == .timber || p == .privateRail ||
      (tribunalLimit && hearsExpenses p == .ota)
    if needsDenial then denied else some t

def expenditureAfter (p : Account) (forum : Bool) (a : LitigatedAct) (d : Int) : Prop :=
  match a with
  | .determination t => t < d ∧ p ≠ .income
  | .proposedDeficiency t => t < d ∧ p = .income
  | .jeopardy t => d > t
  | .refund t opt =>
    let fromDenial := (forum ∧ p ≠ .privateRail ∧ p ≠ .alcohol) ∨
      p ∈ [Account.timber,.privateRail,.income]
    (¬fromDenial ∧ d > t) ∨ (fromDenial ∧ ∃ n, opt = some n ∧ d > n)

theorem expenseTrigger_agrees (p : Account) (f : Bool) (a : LitigatedAct) (d : Int) :
    (expenseTrigger p f a).any (· < d) = true ↔ expenditureAfter p f a d := by
  cases a with
  | refund t opt => cases opt <;> simp [expenseTrigger,hearsExpenses,expenditureAfter] <;> grind
  | _ => simp [expenseTrigger,expenditureAfter] <;> grind

inductive FeeRecipient where
  | individualRepresentative | representativesEmployer | claimant | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Allocate mixed expenses to nonoverlapping issues before applying the limit. -/
structure HearingExpense where
  issue : String
  event : LitigatedAct
  incurredDay : Int
  paidOrIncurredCents : Nat
  reasonableCents : Nat
  representationFee : Bool
  timeInSeconds : Nat
  higherRateJustifiedByLivingCostsOrSpecialFactor : Bool
  individualEntitledToOnlyNominalOrNoFee : Bool
  recipient : FeeRecipient
  deriving Repr, ToJson, FromJson

def normalExpenseCap (p : Account) (e : HearingExpense) : Nat :=
  if p == .income && e.representationFee && e.individualEntitledToOnlyNominalOrNoFee &&
      (e.recipient == .individualRepresentative || e.recipient == .representativesEmployer)
    then e.reasonableCents
    else min e.paidOrIncurredCents e.reasonableCents

def eligibleFee (p : Account) (e : HearingExpense) (n : Nat) : Prop :=
  let enhanced := p = .income ∧ e.recipient ∈ [FeeRecipient.representativesEmployer,.individualRepresentative] ∧
    e.individualEntitledToOnlyNominalOrNoFee ∧ e.representationFee
  (enhanced ∧ n = e.reasonableCents) ∨ (¬enhanced ∧ n ≤ e.reasonableCents ∧
    n ≤ e.paidOrIncurredCents ∧ (n = e.reasonableCents ∨ n = e.paidOrIncurredCents))

theorem normalExpense_agrees (p : Account) (e : HearingExpense) (n : Nat) :
    normalExpenseCap p e = n ↔ eligibleFee p e n := by
  simp [normalExpenseCap,eligibleFee]; grind

def issueCost (p : Account) (forum : Bool) (issues : List String) (e : HearingExpense) : Nat :=
  let included := issues.contains e.issue &&
    (p != .income || e.incurredDay > dayIn2025 ⟨1999,10,10⟩ + 180) &&
    (expenseTrigger p forum e.event).any (· < e.incurredDay)
  if !included then 0 else
    let full := normalExpenseCap p e
    if forum && hearsExpenses p == .stateBoard && e.representationFee &&
        !e.higherRateJustifiedByLivingCostsOrSpecialFactor then min full (7500*e.timeInSeconds/3600)
    else full

def issueCeiling (p : Account) (forum : Bool) (issues : List String) (e : HearingExpense) (n : Nat) : Prop :=
  let allowed := expenditureAfter p forum e.event e.incurredDay ∧ e.issue ∈ issues ∧
    (p = .income → e.incurredDay - dayIn2025 ⟨1999,10,10⟩ > 180)
  let rateLimit := forum ∧ (p = .alcohol ∨ p = .privateRail) ∧ e.representationFee ∧
    ¬e.higherRateJustifiedByLivingCostsOrSpecialFactor
  (¬allowed ∧ n = 0) ∨ (allowed ∧ ∃ amount, eligibleFee p e amount ∧
    ((¬rateLimit ∧ n = amount) ∨ (rateLimit ∧ n ≤ amount ∧ n*3600 ≤ e.timeInSeconds*7500 ∧
      (n = amount ∨ e.timeInSeconds*7500 < (n+1)*3600))))

theorem issueCost_agrees (p : Account) (f : Bool) (is : List String) (e : HearingExpense) (n : Nat) :
    issueCost p f is e = n ↔ issueCeiling p f is e n := by
  unfold issueCeiling issueCost
  simp only [← normalExpense_agrees, ← expenseTrigger_agrees]
  simp [hearsExpenses]
  grind

def allowedCosts (p : Account) (f : Bool) (is : List String) : List HearingExpense → Nat → Prop
  | [], n => n = 0
  | e::es, n => ∃ a b, issueCeiling p f is e a ∧ allowedCosts p f is es b ∧ a + b = n

def costTotal (p : Account) (f : Bool) (is : List String) (es : List HearingExpense) : Nat :=
  (es.map (issueCost p f is)).sum

theorem hearingCosts_agree (p : Account) (f : Bool) (is : List String) (es : List HearingExpense) (n : Nat) :
    costTotal p f is es = n ↔ allowedCosts p f is es n := by
  induction es generalizing n with
  | nil => simp [costTotal,allowedCosts,eq_comm]
  | cons e es ih =>
    rw [allowedCosts]
    simp [←issueCost_agrees,←ih,costTotal]

def representationExample : HearingExpense :=
  ⟨"refund",.refund 23 (some 100),110,9500,9600,true,3600,false,false,.claimant⟩

theorem limits_for_mixed_costs :
    let e := representationExample
    issueCost .sales false ["refund"] {e with incurredDay := 100} = 9500 ∧
    issueCost .sales true ["refund"] {e with incurredDay := 100} = 0 ∧
    issueCost .alcohol true ["refund"] e = 7500 ∧
    issueCost .income true ["refund"] {e with
      paidOrIncurredCents := 0, individualEntitledToOnlyNominalOrNoFee := true,
      recipient := .representativesEmployer} = 9600 ∧
    issueCost .income true ["refund"] {e with
      paidOrIncurredCents := 0, individualEntitledToOnlyNominalOrNoFee := true} = 0 := by decide +kernel

end TaxLaw.CheckCalifornia
