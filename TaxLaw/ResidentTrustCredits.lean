import TaxLaw.CreditBetweenStates
namespace TaxLaw.MembersLaw
open Lean
open Reciprocal
open California (Date)

deriving instance Repr, ToJson, FromJson for Fiduciary

def bothResidents (q : Fiduciary) :=
  (q.caTaxesEstateOrTrustWithoutRegardToSource,q.otherStateTaxesEstateOrTrustWithoutRegardToSource,dual q)
theorem each_state (q : Fiduciary) (v : Bool × Bool × Bool) :
    some (bothResidents q) = some v ↔
    v.1 = q.caTaxesEstateOrTrustWithoutRegardToSource ∧
    v.2.1 = q.otherStateTaxesEstateOrTrustWithoutRegardToSource ∧ (v.2.2 ↔ v.1 ∧ v.2.1) := by
  rcases v with ⟨_,_,_⟩; simp [bothResidents,dual];grind

def trustCan (person : Bool) (q : Fiduciary) :=
  !q.illegalDiscrimination &&
    (if person then q.caResidentBeneficiaryTaxedUnderChapter9 else dual q)
def trustAmount (person : Bool) (q : Fiduciary) :=
  if q.incomeHere > 0 && q.overlap.otherAGI > 0 then
    some (if trustCan person q then California.otherStateCredit q.overlap q.taxHere q.incomeHere else 0)
  else none

theorem subject_and_limits (person : Bool) (q : Fiduciary) (v : Int) :
    trustAmount person q = some v ↔ 0 < q.incomeHere ∧ 0 < q.overlap.otherAGI ∧
    v = (if ¬q.illegalDiscrimination ∧ ((person ∧ q.caResidentBeneficiaryTaxedUnderChapter9) ∨
         (¬person ∧ q.caTaxesEstateOrTrustWithoutRegardToSource ∧ q.otherStateTaxesEstateOrTrustWithoutRegardToSource))
       then min (California.portion q.taxHere (California.share q.overlap.doubleTaxedHere q.incomeHere))
         (California.portion q.overlap.taxPaidThere (California.share q.overlap.doubleTaxedThere q.overlap.otherAGI))
       else 0) := by
  cases person <;> simp [trustAmount,trustCan,dual,California.otherStateCredit] <;> grind

def vetoByLaw (x : Bool × Nat) := if x.1 then 0 else x.2
theorem general_veto (x : Bool × Nat) (v : Nat) :
    some (vetoByLaw x) = some v ↔ (x.1 → v = 0) ∧ (¬x.1 → v = x.2) := by
  unfold vetoByLaw; grind

/-- The refund must be of taxes to which an allowed credit relates.
    The amount of credit attributable to that refund is established
    separately. It may be smaller than the refund. -/
structure Notice where
  previouslyAllowed : Nat
  thoseTaxesCreditedOrRefunded : Nat
  allowedOnReturnedPortion : Nat
  noticeAndDemand : Bool
  deriving Repr,ToJson,FromJson
def reportDue (q : Notice) :=
  if q.allowedOnReturnedPortion > min q.previouslyAllowed q.thoseTaxesCreditedOrRefunded then none else
    some (q.previouslyAllowed > 0 && q.thoseTaxesCreditedOrRefunded > 0,
          if q.noticeAndDemand then q.allowedOnReturnedPortion else 0)

theorem upon_demand (q : Notice) (v : Bool × Nat) :
    reportDue q = some v ↔ q.allowedOnReturnedPortion ≤ q.previouslyAllowed ∧
    q.allowedOnReturnedPortion ≤ q.thoseTaxesCreditedOrRefunded ∧
    (v.1 ↔ 0 < q.previouslyAllowed ∧ 0 < q.thoseTaxesCreditedOrRefunded) ∧
    (q.noticeAndDemand → v.2 = q.allowedOnReturnedPortion) ∧
    (¬q.noticeAndDemand → v.2 = 0) := by
  rcases v with ⟨t,n⟩
  cases t <;> simp [reportDue] <;> grind

structure Accrual where
  creditAllowedOn : Date
  payment : Date
  principalDollars : Nat
  deriving Repr,ToJson,FromJson
def accrued (q : Accrual) := if interval q.creditAllowedOn q.payment then
    some (chargeOnReversal q.principalDollars q.creditAllowedOn q.payment) else none
theorem interest_interval (q : Accrual) (v : Nat) :
    accrued q = some v ↔ q.creditAllowedOn.valid ∧ q.payment.valid ∧
    2025 ≤ q.creditAllowedOn.year ∧ q.payment.year ≤ 2026 ∧ q.creditAllowedOn.stamp ≤ q.payment.stamp ∧
    v = interestCents (100*q.principalDollars)
      (splitRate (civilDay q.creditAllowedOn) (civilDay q.payment) (civilDay ⟨2025,7,1⟩)) := by
  simp only [accrued,chargeOnReversal,Home.ordinal,interval,Bool.and_eq_true,decide_eq_true_eq]
  grind
def trustIncome : Fiduciary := ⟨true,true,false,false,70000,4300,⟨25000,32000,78000,6500⟩⟩
end TaxLaw.MembersLaw
