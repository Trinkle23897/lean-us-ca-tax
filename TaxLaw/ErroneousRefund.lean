import TaxLaw.LevyExtension
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
-- The subject is one disjoint refund/credit portion. Amounts under
-- different claim or suit periods must be processed separately.
inductive Kind where
  | internalRevenueTax | interest | assessablePenalty | additionalAmount | additionToTax | other
  deriving DecidableEq,Repr,ToJson,FromJson
structure ReturnedAmount where
  terms : Remedy.WrongRefund
  kind : Kind
  treatedAsTaxForTheseSections : Bool
  creditInstead : Bool
  principalCents : Nat
  suitBegun : Date
  deriving Repr,ToJson,FromJson
def isTax (v : ReturnedAmount) := v.kind == .internalRevenueTax || v.treatedAsTaxForTheseSections
def inError (s : Remedy.WrongRefund) :=
   (s.paidBeyondClaimPeriod ∧ ¬s.claimTimely) ∨
   (s.claimTimely ∧ s.claimDenied ∧ s.issuedBeyondSuitPeriod ∧ ¬s.timelySuit)
theorem no_timely_exception (s : Remedy.WrongRefund) : Remedy.wrong s ↔ inError s := by
  simp [inError,Remedy.wrong];grind
def errorByLaw (q : ReturnedAmount) := !q.creditInstead && isTax q && Remedy.wrong q.terms
def voidCredit (q : ReturnedAmount) := q.creditInstead &&
   ((isTax q && Remedy.wrong q.terms) || q.terms.creditAgainst6401aTimeBar)
def repayable (q : ReturnedAmount) := !q.creditInstead && isTax q && Remedy.recover q.terms
abbrev wrongTime (q : ReturnedAmount) := q.suitBegun.stamp ≤ (Remedy.suitBy q.terms).stamp
structure ReturnedResult where
  erroneous6514 : Bool
  voidCredit : Bool
  usMayRecoverUnder7405a : Bool
  usMayRecoverUnder7405b : Bool
  limitation6532b : Option LimitCheck
  bearInterest6621From : Option Date
  recoveryPrincipalCents : Nat
  deriving Repr,DecidableEq,ToJson
def returnDates (q : ReturnedAmount) :=
  q.terms.paid.valid && q.suitBegun.valid && q.terms.paid.stamp ≤ q.suitBegun.stamp
def recoverableInTime (q : ReturnedAmount) := repayable q && decide (wrongTime q)
def payback (q : ReturnedAmount) : ReturnedResult :=
  let yes := recoverableInTime q
  ⟨errorByLaw q,voidCredit q,yes && errorByLaw q,yes && !errorByLaw q,
    if repayable q then some ⟨Remedy.suitBy q.terms,decide (wrongTime q)⟩ else none,
    if yes && q.kind != .other then some q.terms.paid else none,
    if yes then q.principalCents else 0⟩
theorem refunds_and_credits (q : ReturnedAmount) :
    ((payback q).erroneous6514 ↔ ¬q.creditInstead ∧ isTax q ∧ inError q.terms) ∧
    ((payback q).voidCredit ↔ q.creditInstead ∧
       ((isTax q ∧ inError q.terms) ∨ q.terms.creditAgainst6401aTimeBar)) := by
  simp [payback,errorByLaw,voidCredit,no_timely_exception,and_assoc]
theorem repayment_bases (q : ReturnedAmount) :
    ((payback q).usMayRecoverUnder7405a ↔ ¬q.creditInstead ∧ isTax q ∧ inError q.terms ∧ wrongTime q) ∧
    ((payback q).usMayRecoverUnder7405b ↔ ¬q.creditInstead ∧ isTax q ∧ ¬inError q.terms ∧
      q.terms.independentlyErroneous ∧ wrongTime q) := by
  simp only [←no_timely_exception]
  simp [payback,errorByLaw,recoverableInTime,repayable,Remedy.recover];grind
theorem not_two_recoveries (q : ReturnedAmount) :
    ¬((payback q).usMayRecoverUnder7405a ∧ (payback q).usMayRecoverUnder7405b) := by
  rw [(repayment_bases _).1,(repayment_bases _).2];grind
theorem refund_fraud (q : ReturnedAmount) :
    Remedy.suitBy q.terms = Procedure.months q.terms.paid
      (if q.terms.fraudOrMaterialMisrepresentationCaused then 60 else 24) := rfl
end TaxLaw.LiteralLaw
