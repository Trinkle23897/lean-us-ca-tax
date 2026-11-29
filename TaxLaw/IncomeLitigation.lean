import TaxLaw.IncomeLimitDate
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
structure IncomeSuit where
  steps : CourtSteps
  claimsComputedAndAssessedTaxVoidInWholeOrPart : Bool
  paidTaxBeforeSuit : Bool
  paidCents : Nat
  ftbDeniedBeforeSuit : Bool
  deriving Repr,ToJson,FromJson
def afterDenied (v : IncomeSuit) := v.paidTaxBeforeSuit && v.ftbDeniedBeforeSuit &&
    v.claimsComputedAndAssessedTaxVoidInWholeOrPart &&
    v.steps.taxpayerSuingOnRefundClaim && v.steps.refundOrCredit &&
    recoveryTerms v.steps .franchise v.paidCents
-- Separate the actual denial route from §19385. This evaluates
-- express permission only. Payment, validity of claim, time, and
-- jurisdiction must be checked together before commencing an action.
structure FTBApproval where
  under19382 : Bool
  referred19385 : Bool
  deriving Repr,ToJson,DecidableEq
def incomeClaim (x : IncomeSuit) : Option FTBApproval :=
  if chronology x.steps then some ⟨afterDenied x,beforeNotice .ftb x.steps⟩ else none
def IncomeAction (x : IncomeSuit) (v : FTBApproval) :=
  chronology x.steps ∧
  (v.under19382 ↔ x.paidTaxBeforeSuit ∧ x.ftbDeniedBeforeSuit ∧
      x.claimsComputedAndAssessedTaxVoidInWholeOrPart ∧
      x.steps.taxpayerSuingOnRefundClaim ∧ x.steps.refundOrCredit ∧ Requested x.steps .franchise x.paidCents) ∧
  (v.referred19385 ↔ AfterSilence .ftb x.steps)
theorem income_or_denial (x : IncomeSuit) (v : FTBApproval) :
    incomeClaim x = some v ↔ IncomeAction x v := by
  have w : afterDenied x ↔ x.paidTaxBeforeSuit ∧ x.ftbDeniedBeforeSuit ∧
      x.claimsComputedAndAssessedTaxVoidInWholeOrPart ∧
      x.steps.taxpayerSuingOnRefundClaim ∧ x.steps.refundOrCredit ∧ Requested x.steps .franchise x.paidCents := by
      simp [afterDenied,requests,and_assoc]
  unfold IncomeAction; rw [←w,←may_treat_denied];cases v;unfold incomeClaim;split <;> grind
structure AppliedCredit where
  offsetSatisfiesLiabilityBeingSuedOn : Bool
  allowed : Date
  otherTaxOriginallyOverpaid : Date
  deriving Repr,ToJson,FromJson
def deemedPayment (a : AppliedCredit) : Option (Option Date) :=
  if !a.offsetSatisfiesLiabilityBeingSuedOn then some none
  else if a.allowed.valid then some (some a.allowed) else none
def DeemedPaid (a : AppliedCredit) : Option Date → Prop
  | none => ¬a.offsetSatisfiesLiabilityBeingSuedOn
  | some d => a.offsetSatisfiesLiabilityBeingSuedOn ∧ a.allowed.valid ∧ d = a.allowed
theorem allowed_not_collected (a : AppliedCredit) (d : Option Date) :
    deemedPayment a = some d ↔ DeemedPaid a d := by
  cases d <;> unfold deemedPayment DeemedPaid <;> split <;> (try split) <;> grind
theorem overpayment_does_not_start (early : Date) (p : AppliedCredit) :
    deemedPayment {p with otherTaxOriginallyOverpaid:=early} = deemedPayment p := rfl
end TaxLaw.LiteralLaw
