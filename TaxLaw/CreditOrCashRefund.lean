import TaxLaw.NoticesOnRentalReturns
import TaxLaw.HiringCredits
namespace TaxLaw.AnnualTaxLaw
open Lean
open Incentives (DisabilityInsurance approvedRefund denial RefundDecision)
deriving instance Repr, ToJson, FromJson for DisabilityInsurance
deriving instance Repr, ToJson for RefundDecision

/-- Entitlement under UIC §1176 must be established separately.
    FTB denial precludes remedies under RTC Part 10 in both
    denial branches. Protest, when available, lies with EDD. -/
def refundOutcome (x : DisabilityInsurance) : RefundDecision × Bool :=
  if x.deniedByFTB then (denial x, true) else (approvedRefund x, false)

def RefundAction (x : DisabilityInsurance) (r : RefundDecision × Bool) :=
  (r.2 ↔ x.deniedByFTB) ∧ match r.1 with
    | .offsetAndRefund amount cash =>
        ¬x.deniedByFTB ∧ amount+cash=x.entitlementUnderUIC1176 ∧
          amount≤x.taxAfterOther ∧ (0<cash → amount=x.taxAfterOther)
    | .notifyFinal => x.deniedByFTB ∧ ¬x.protestedUnderUIC1176_5
    | .notifyAndProtestAtEDD => x.deniedByFTB ∧ x.protestedUnderUIC1176_5

theorem refund_or_protest (x : DisabilityInsurance) (r : RefundDecision × Bool) :
    some (refundOutcome x)=some r ↔ RefundAction x r := by
  obtain ⟨decision,b⟩ := r
  cases d : x.deniedByFTB <;> cases p : x.protestedUnderUIC1176_5 <;>
    cases decision <;> simp [refundOutcome,approvedRefund,denial,RefundAction,d,p] <;> grind

def refundFacts (denied protested : Bool) : DisabilityInsurance :=
  ⟨900,725,denied,protested⟩
end TaxLaw.AnnualTaxLaw
