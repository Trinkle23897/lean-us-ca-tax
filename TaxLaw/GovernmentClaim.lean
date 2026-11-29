import TaxLaw.ErroneousRefund
namespace TaxLaw.LiteralLaw
open Lean
def MayRecoverA (q : ReturnedAmount) := ¬q.creditInstead ∧ isTax q ∧ inError q.terms ∧ wrongTime q
def MayRecoverB (q : ReturnedAmount) :=
    ¬q.creditInstead ∧ isTax q ∧ ¬inError q.terms ∧ q.terms.independentlyErroneous ∧ wrongTime q
def UsualResult (q : ReturnedAmount) (y : ReturnedResult) :=
   (y.erroneous6514 ↔ ¬q.creditInstead ∧ isTax q ∧ inError q.terms) ∧
   (y.voidCredit ↔ q.creditInstead ∧ ((isTax q ∧ inError q.terms) ∨ q.terms.creditAgainst6401aTimeBar)) ∧
   (y.usMayRecoverUnder7405a ↔ MayRecoverA q) ∧ (y.usMayRecoverUnder7405b ↔ MayRecoverB q) ∧
   y.limitation6532b = (if repayable q then some ⟨Remedy.suitBy q.terms,decide (wrongTime q)⟩ else none) ∧
   y.bearInterest6621From = (if (y.usMayRecoverUnder7405a || y.usMayRecoverUnder7405b) && q.kind != .other
        then some q.terms.paid else none) ∧
   y.recoveryPrincipalCents = (if y.usMayRecoverUnder7405a || y.usMayRecoverUnder7405b then q.principalCents else 0)
theorem own_terms (q : ReturnedAmount) : UsualResult q (payback q) := by
  have first := refunds_and_credits q
  have second := repayment_bases q
  have has : ((payback q).usMayRecoverUnder7405a || (payback q).usMayRecoverUnder7405b) =
      recoverableInTime q := by
    unfold payback; cases recoverableInTime q <;> cases errorByLaw q <;> simp
  refine ⟨first.1,first.2,second.1,second.2,rfl,?_,?_⟩ <;> rw [has] <;> rfl
def govSuit (q : ReturnedAmount) := if returnDates q then some (payback q) else none
def USRecovery (q : ReturnedAmount) (r : ReturnedResult) := returnDates q ∧ UsualResult q r
theorem government_recovery (q : ReturnedAmount) (r : ReturnedResult) :
    govSuit q = some r ↔ USRecovery q r := by
  by_cases h : returnDates q <;> simp [govSuit,USRecovery,h]
  have one := own_terms q
  constructor
  · rintro rfl; exact one
  · intro ok
    obtain ⟨a,b,c,d,e,f,g⟩ := one
    obtain ⟨a',b',c',d',e',f',g'⟩ := ok
    cases k : payback q;cases r;grind
end TaxLaw.LiteralLaw
