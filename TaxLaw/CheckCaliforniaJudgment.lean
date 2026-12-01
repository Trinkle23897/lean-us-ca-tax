import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive DebtKind where
  | salesUseTax | timberYieldOrReserveTax | otherTax | fee | surcharge | interest | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Amounts from the plaintiff's own accounts. Future or discharged debts
    have no due balance. Some statutes additionally require payability. -/
structure DebtorBalance where
  account : Account
  category : DebtKind
  dueCents : Nat
  payable : Bool
  deriving Repr, ToJson, FromJson

inductive OffsetScope where
  | salesUse | timber | allPayableTaxes | allTaxes | samePartAmounts
  | fuelTaxes | fuelAmounts | surcharges | fees | taxAndInterest
  deriving Repr, DecidableEq

def eligibleDebt (p : Account) (k : OffsetScope) (b : DebtorBalance) : Bool :=
  let fuel := b.account == .useFuel || b.account == .motorFuel || b.account == .diesel
  let tax := b.category == .otherTax || b.category == .timberYieldOrReserveTax || b.category == .salesUseTax
  match k with
  | .salesUse => b.payable && b.category == .salesUseTax
  | .timber => b.payable && b.category == .timberYieldOrReserveTax
  | .allPayableTaxes => b.payable && tax
  | .allTaxes => tax
  | .samePartAmounts => b.account == p
  | .fuelTaxes => fuel && tax
  | .fuelAmounts => fuel
  | .surcharges => b.payable && b.category == .surcharge
  | .fees => b.category == .fee
  | .taxAndInterest => b.category == .interest || tax

def debtLaw (p : Account) (k : OffsetScope) (b : DebtorBalance) : Prop :=
  let tax := b.category ∈ [DebtKind.salesUseTax, .timberYieldOrReserveTax, .otherTax]
  let threeParts := b.account ∈ [Account.motorFuel, .useFuel, .diesel]
  match k with
  | .salesUse => b.category = .salesUseTax ∧ b.payable
  | .timber => b.category = .timberYieldOrReserveTax ∧ b.payable
  | .allPayableTaxes => tax ∧ b.payable
  | .allTaxes => tax
  | .samePartAmounts => b.account = p
  | .fuelTaxes => tax ∧ threeParts
  | .fuelAmounts => threeParts
  | .surcharges => b.category = .surcharge ∧ b.payable
  | .fees => b.category = .fee
  | .taxAndInterest => tax ∨ b.category = .interest

theorem eligible_agrees (p : Account) (k : OffsetScope) (b : DebtorBalance) :
    eligibleDebt p k b = true ↔ debtLaw p k b := by
  cases k <;> simp [debtLaw,eligibleDebt] <;> grind

def dueTotal (p : Account) (k : OffsetScope) (items : List DebtorBalance) : Nat :=
  ((items.filter (eligibleDebt p k)).map DebtorBalance.dueCents).sum

def debtLedger (p : Account) (k : OffsetScope) : List DebtorBalance → Nat → Prop
  | [], sum => sum = 0
  | b :: rest, sum =>
    (debtLaw p k b ∧ ∃ sub, debtLedger p k rest sub ∧ sum = sub + b.dueCents) ∨
    (¬debtLaw p k b ∧ debtLedger p k rest sum)

theorem ledger_agrees (p : Account) (k : OffsetScope) (bs : List DebtorBalance) (n : Nat) :
    dueTotal p k bs = n ↔ debtLedger p k bs n := by
  induction bs generalizing n with
  | nil => simp [dueTotal,debtLedger,eq_comm]
  | cons b rest ih =>
    cases h : eligibleDebt p k b <;>
      simp [dueTotal,debtLedger,← ih,← eligible_agrees,h] <;> omega

inductive TaxRecipient where
  | plaintiff | taxpayer | trust | estate | reorganizationSuccessor | mergerSuccessor
  | consolidationSuccessor | stockholdersOnDissolution
  deriving Repr, DecidableEq, ToJson, FromJson

inductive TaxpayerStatus where
  | normal | trustAdministering | estateAdministering | reorganized | merged | consolidated | dissolved
  deriving Repr, DecidableEq, ToJson, FromJson

def payee (status : TaxpayerStatus) : TaxRecipient :=
  match status with
  | .normal => .taxpayer
  | .trustAdministering => .trust
  | .estateAdministering => .estate
  | .reorganized => .reorganizationSuccessor
  | .merged => .mergerSuccessor
  | .consolidated => .consolidationSuccessor
  | .dissolved => .stockholdersOnDissolution

structure Recovery where
  account : Account
  judgmentForPlaintiff : Bool
  judgmentAgainstFTB : Bool
  rtcJudgmentBasis : Nat
  awardedCents : Nat
  status : TaxpayerStatus
  balances : List DebtorBalance
  deriving Repr, ToJson, FromJson

structure Allocation where
  creditFirstCents : Nat
  refundBalanceCents : Nat
  refundTo : TaxRecipient
  thisSectionRequiresTreasurerOnControllerWarrant : Bool
  deriving Repr, DecidableEq, ToJson

def judgmentRun (p : Account) (k : OffsetScope) (x : Recovery) : Outcome Allocation :=
  let won := if p == .income then x.judgmentAgainstFTB else x.judgmentForPlaintiff
  let n := dueTotal p k x.balances
  ordinaryWhen (x.account == p && won && (p != .storage || x.rtcJudgmentBasis == 50145))
    ⟨min x.awardedCents n, x.awardedCents - n, if p == .income then payee x.status else .plaintiff, p == .income⟩

def judgmentLaw (p : Account) (k : OffsetScope) (x : Recovery) : Outcome Allocation → Prop :=
  effectLaw (p = x.account ∧ (p = .storage → x.rtcJudgmentBasis = 50145) ∧
    ((p = .income ∧ x.judgmentAgainstFTB) ∨ (p ≠ .income ∧ x.judgmentForPlaintiff))) fun a =>
    (∃ n, debtLedger p k x.balances n ∧ a.creditFirstCents ≤ n ∧
      a.creditFirstCents + a.refundBalanceCents = x.awardedCents ∧
      (a.creditFirstCents = n ∨ a.refundBalanceCents = 0)) ∧
    ((p = .income ∧ a.refundTo = payee x.status ∧ a.thisSectionRequiresTreasurerOnControllerWarrant) ∨
     (p ≠ .income ∧ a.refundTo = .plaintiff ∧ ¬a.thisSectionRequiresTreasurerOnControllerWarrant))

theorem judgment_agrees (p : Account) (k : OffsetScope) (x : Recovery) (y : Outcome Allocation) :
    judgmentRun p k x = y ↔ judgmentLaw p k x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨credit,refund,recipient,warrant⟩
    simp only [Allocation.mk.injEq,← ledger_agrees]
    by_cases h : p = .income <;> simp [h] <;> grind

def recoverySample (p : Account) : Recovery :=
  let tax := match p with
    | .timber => .timberYieldOrReserveTax
    | .sales => .salesUseTax
    | .energy | .emergencyPhone => .surcharge
    | .storage | .feeCollection | .waste | .oil => .fee
    | _ => DebtKind.otherTax
  ⟨p,true,p == .income,if p == .storage then 50145 else 0,10000,.normal,
    [⟨p,tax,2000,true⟩,⟨p,.interest,200,true⟩]⟩

def judgment (p : Account) (k : OffsetScope) : Rule :=
  rule (judgmentLaw p k) (judgmentRun p k) (judgment_agrees p k) (recoverySample p)

theorem credits_exhaust_balance_first :
    judgmentRun .motorFuel .fuelTaxes (recoverySample .motorFuel) = .ordinary ⟨2000,8000,.plaintiff,false⟩ ∧
    judgmentRun .diesel .fuelAmounts (recoverySample .diesel) = .ordinary ⟨2200,7800,.plaintiff,false⟩ ∧
    judgmentRun .income .taxAndInterest { recoverySample .income with status := .merged, awardedCents := 50 } =
      .ordinary ⟨50,0,.mergerSuccessor,true⟩ ∧
    judgmentRun .storage .fees { recoverySample .storage with rtcJudgmentBasis := 50146 } = .outside := by decide +kernel

end TaxLaw.CheckCalifornia
