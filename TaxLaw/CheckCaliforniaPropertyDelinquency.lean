import TaxLaw.CheckCaliforniaPropertyBills
import TaxLaw.CheckCaliforniaFinality

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- One installment. Receipts are posted to principal at their legally
    effective times, including any statutory postmark rule. -/
structure SecuredPayments where
  calendar : SecuredCalendar
  onSecuredRoll : Bool
  kind : PropertyClass
  installmentDueCents : Nat
  posted : List (Cutoff × Nat)
  governingBillSentOn : Option Int
  collectorFailedToSendToEitherAuthorizedAddress : Bool
  assesseeOrOwnerDemonstratedThatFailureCausedDelinquency : Bool
  fire : FireProperty
  deriving Repr, ToJson, FromJson

def entriesOf (x : SecuredPayments) := x.posted.map fun (t,n) => (t.time,n)

def propertyBillRelief (x : SecuredPayments) : Bool :=
  (x.collectorFailedToSendToEitherAuthorizedAddress && x.assesseeOrOwnerDemonstratedThatFailureCausedDelinquency) ||
    x.governingBillSentOn.any fun sent =>
       x.installmentDueCents ≤ paidThrough ((sent+31)*86400-1) (entriesOf x)

def paymentOrFault (x : SecuredPayments) : Prop :=
  (x.assesseeOrOwnerDemonstratedThatFailureCausedDelinquency ∧ x.collectorFailedToSendToEitherAuthorizedAddress) ∨
    ∃ sent n, x.governingBillSentOn = some sent ∧
      paymentLedger ((sent+30)*86400+86399) (entriesOf x) n ∧ n ≥ x.installmentDueCents

theorem property_bill_relief_agrees (x : SecuredPayments) :
    propertyBillRelief x = true ↔ paymentOrFault x := by
  simp [propertyBillRelief,paymentOrFault,Option.any_eq_true,← paid_agrees]; grind

structure DelinquencyCharge where
  statutoryCutoff : Cutoff
  principalUnpaidAtCutoffCents : Nat
  /-- Reviewed after the §2610.5 payment interval. Separate subsequent
      cancellation orders, if granted, are applied to this amount. -/
  attachedPenaltyTenthsOfCent : Nat
  fireSuspensionThrough : Option California.Date
  deriving Repr, DecidableEq, ToJson

def assessedLate (x : SecuredPayments) (t : Cutoff) : DelinquencyCharge :=
  let balance := x.installmentDueCents - paidThrough t.time (entriesOf x)
  let fire := fireCancellation x.fire t.day
  ⟨t,balance,if fire || propertyBillRelief x then 0 else balance,
    if fire then some ⟨2026,4,10⟩ else none⟩

def lateResult (x : SecuredPayments) (t : Cutoff) (a : DelinquencyCharge) : Prop :=
  a.statutoryCutoff = t ∧
  (∃ paid, paymentLedger t.time (entriesOf x) paid ∧
      a.principalUnpaidAtCutoffCents + min paid x.installmentDueCents = x.installmentDueCents) ∧
  ((suspendedIn2025 x.fire t.day ∧ a.fireSuspensionThrough = some ⟨2026,4,10⟩) ∨
    (¬suspendedIn2025 x.fire t.day ∧ a.fireSuspensionThrough = none)) ∧
  (((paymentOrFault x ∨ suspendedIn2025 x.fire t.day) ∧ a.attachedPenaltyTenthsOfCent = 0) ∨
    (¬paymentOrFault x ∧ ¬suspendedIn2025 x.fire t.day ∧
      a.attachedPenaltyTenthsOfCent = a.principalUnpaidAtCutoffCents))

theorem assessedLate_agrees (x : SecuredPayments) (t : Cutoff) (a : DelinquencyCharge) :
    assessedLate x t = a ↔ lateResult x t a := by
  cases a
  simp [assessedLate,lateResult,← paid_agrees,← cancellation_agrees,← property_bill_relief_agrees]; grind

def securedPenaltyRun (alt second : Bool) (x : SecuredPayments) : Outcome DelinquencyCharge :=
  let c := x.calendar
  if alternative c.roll != alt || !x.onSecuredRoll || second != c.secondInstallment ||
      (second && !alt && !realty x.kind) then .outside
  else match nextCutoff false (nominalDay c.roll.fiscalYear second) c.consecutiveDaysStartingAtNominalDeadline with
  | none => .needs "County calendar through the first eligible business day"
  | some t => .ordinary (assessedLate x t)

def securedPenaltyLaw (alt second : Bool) (x : SecuredPayments) (y : Outcome DelinquencyCharge) : Prop :=
  let c := x.calendar
  let covered := x.onSecuredRoll ∧ c.secondInstallment = second ∧ (alt ↔ supervisorsOrdered c.roll) ∧
    (second → alt ∨ x.kind = .possessoryInterest ∨ x.kind = .realEstate)
  let deadline := allowedCutoff false (nominalDay c.roll.fiscalYear second)
    c.consecutiveDaysStartingAtNominalDeadline
  match y with
  | .outside => ¬covered
  | .needs q => covered ∧ (∀ d, ¬deadline d) ∧ q = "County calendar through the first eligible business day"
  | .ordinary e => covered ∧ ∃ d, deadline d ∧ lateResult x d e
  | .special _ => False

theorem securedPenalty_agrees (alt second : Bool) (x : SecuredPayments) (y : Outcome DelinquencyCharge) :
    securedPenaltyRun alt second x = y ↔ securedPenaltyLaw alt second x y := by
  cases h : nextCutoff false (nominalDay x.calendar.roll.fiscalYear second)
      x.calendar.consecutiveDaysStartingAtNominalDeadline <;>
    cases y <;> simp [securedPenaltyLaw,securedPenaltyRun,← alternative_agrees,← cutoff_agrees,
      ← assessedLate_agrees,h,realty] <;> grind

def paymentExample (alt second : Bool) : SecuredPayments :=
  let c := {sampleCounty alt with fiscalYear := if second then .ending2025 else .starting2025}
  let d := nominalDay c.fiscalYear second
  ⟨⟨c,second,[openCounty]⟩,true,.realEstate,50000,
    [(⟨d,61200⟩,20000),(⟨d,61201⟩,30000)],some (d-45),false,false,fireExample⟩

def securedPenalty (alt second : Bool) : Rule :=
  rule (securedPenaltyLaw alt second) (securedPenaltyRun alt second) (securedPenalty_agrees alt second)
    (paymentExample alt second)

theorem timely_part_and_2025_suspension :
    securedPenaltyRun true true (paymentExample true true) = .ordinary ⟨⟨100,61200⟩,30000,0,some ⟨2026,4,10⟩⟩ ∧
    securedPenaltyRun false false {paymentExample false false with
        fire := {fireExample with taxesPaidThroughImpoundAccount := true}} =
      .ordinary ⟨⟨344,61200⟩,30000,30000,none⟩ ∧
    securedPenaltyRun false false {paymentExample false false with
        fire := {fireExample with propertyZIP := 94102}, governingBillSentOn := some 314} =
      .ordinary ⟨⟨344,61200⟩,30000,0,none⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
