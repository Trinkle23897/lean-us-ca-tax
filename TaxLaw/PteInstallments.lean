import TaxLaw.PteDates
namespace TaxLaw.PteLedger
open Lean
open Quoted
open California (Date)

structure Evidence where
  /-- Verified for this entity, distinct from its owner's address. -/
  laFireRelief : Option Bool
  filingExtensionApplies : Option Bool
  calendar2025NoOtherPostponements : Bool
  originalWith3804AndTaxLine : Bool
  actualFiling : Date
  accountAndSeparatePaymentMethodConfirmed : Bool
  deposits : List Payment
  deriving FromJson, ToJson, Repr

def valid (p : Payment) := p.receipt ≠ "" && p.effective.valid && p.cashPaid.valid &&
  (!thisElection p || (p.effective.year ≥ 2025 && p.cashPaid.year ≥ 2025))

def known (xs : Evidence) :=
  xs.calendar2025NoOtherPostponements && xs.accountAndSeparatePaymentMethodConfirmed &&
    xs.actualFiling.valid && xs.actualFiling.stamp ≥ 20251231 &&
    xs.deposits.length ≤ 200 && xs.deposits.all valid &&
    decide (xs.deposits.map Payment.receipt).Nodup

structure Assessment where
  prepaymentDeadline : Date
  firstRequiredCents : Nat
  firstByDeadline : Nat
  firstShortCents : Nat
  filingDeadline : Date
  originalElectionFiled : Bool
  prepaymentAndFilingPass : Bool
  expectedIfValid : Nat
  paidDuring2025 : Nat
  balanceDeadline : Date
  paidThroughBalanceDeadline : Nat
  otherwiseDueShort : Nat
  totalDesignated : Nat
  deriving ToJson, Repr

def required (prior : Nat) := max 100000 (50*prior)
def assess (prior tax : Nat) (e : Evidence) (la extended : Bool) : Assessment :=
  let due := initial la
  let one := byDate due e.deposits
  let gap := required prior - 100*one
  let filed := e.originalWith3804AndTaxLine && e.actualFiling.stamp ≤ (fileBy extended).stamp
  let through := byDate payBalance e.deposits
  ⟨due,required prior,one,gap,fileBy extended,filed,filed && gap == 0,tax,thisCashYear e.deposits,
    payBalance,through,tax-through,sumIf (fun _ => true) e.deposits⟩

theorem installment_rule (prior tax : Nat) (e : Evidence) (la ext : Bool) :
    (assess prior tax e la ext).prepaymentAndFilingPass = true ↔
      e.originalWith3804AndTaxLine ∧ e.actualFiling.stamp ≤ (fileBy ext).stamp ∧
      1000 ≤ byDate (initial la) e.deposits ∧ prior ≤ 2*byDate (initial la) e.deposits := by
  simp only [assess,required,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  grind

theorem extension_not_payment (prior tax : Nat) (e : Evidence) (la : Bool) :
    (assess prior tax e la false).otherwiseDueShort = (assess prior tax e la true).otherwiseDueShort ∧
    (assess prior tax e la false).firstShortCents = (assess prior tax e la true).firstShortCents :=
  ⟨rfl,rfl⟩

theorem fire_changes_outcome (prior tax : Nat) (e : Evidence) (ext : Bool) :
    ((assess prior tax e true ext).prepaymentAndFilingPass ∧
      ¬(assess prior tax e false ext).prepaymentAndFilingPass) ↔
      e.originalWith3804AndTaxLine ∧ e.actualFiling.stamp ≤ (fileBy ext).stamp ∧
      100*byDate (initial false) e.deposits < required prior ∧
      required prior ≤ 100*byDate (initial true) e.deposits := by
  simp only [assess,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  grind

def check (prior tax : Nat) (e : Evidence) : Except String Assessment := do
  if !known e then throw "Verify calendar year, dates, payment method, posting and unique receipts"
  let some la := e.laFireRelief | throw "Confirm wildfire postponement for this entity"
  let some ext := e.filingExtensionApplies | throw "Check filing extension and suspension status"
  return assess prior tax e la ext

theorem payment_evidence (prior tax : Nat) (e : Evidence) (a : Assessment)
    (ok : check prior tax e = .ok a) :
    known e ∧ (e.deposits.map Payment.receipt).Nodup ∧ ∃ la ext,
      e.laFireRelief = some la ∧ e.filingExtensionApplies = some ext ∧
      assess prior tax e la ext = a := by
  unfold check at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i h
  have valid : known e := by simpa using h
  refine ⟨valid,?_,?_⟩
  · simp only [known,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.2
  · split at ok <;> try contradiction
    rename_i la p
    split at ok <;> try contradiction
    rename_i ext q
    exact ⟨la,ext,p,q,Except.ok.inj ok⟩
end TaxLaw.PteLedger
