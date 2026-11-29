import TaxLaw.DistributionFromAdvisedFund
namespace TaxLaw.AnnualTaxLaw
open Lean
open Charity
structure LinkedPayment where
  recipient170cExceptGovernment : Bool
  partContributionAndPartExchange : Bool
  exclusivelyReligiousOrganization : Bool
  soleIntangibleReligiousBenefitNotOrdinarilySold : Bool
  moneyCents : Nat
  noncashValueCents : Nat
  benefitEstimateCents : Nat
  deriving Repr,ToJson,FromJson

def coveredPayment (x : LinkedPayment) : Prop :=
   x.recipient170cExceptGovernment ∧ x.partContributionAndPartExchange ∧
   ¬(x.exclusivelyReligiousOrganization ∧ x.soleIntangibleReligiousBenefitNotOrdinarilySold) ∧
   7500 < x.moneyCents+x.noncashValueCents

structure StatementDue where
  writtenAtSolicitationOrReceipt : Bool
  goodFaithBenefitCents : Nat
  estimatedDeductibleCeilingCents : Nat
  deriving DecidableEq,Repr,ToJson

/-- Round up only for the strict threshold in noticeDue. All statement amounts
    retain cents. The excess-value limit must be explained to the donor. -/
def statement6115 (x : LinkedPayment) : Option StatementDue :=
  let received := x.moneyCents+x.noncashValueCents
  let religious := x.exclusivelyReligiousOrganization && x.soleIntangibleReligiousBenefitNotOrdinarilySold
  if noticeDue ⟨x.recipient170cExceptGovernment,x.partContributionAndPartExchange,religious,(received+99)/100,0⟩
  then some ⟨true,x.benefitEstimateCents,received-x.benefitEstimateCents⟩ else none

theorem gross_before_estimate (x : LinkedPayment) (v : Option StatementDue) :
    some (statement6115 x)=some v ↔
       (¬coveredPayment x → v=none) ∧
       (coveredPayment x → v=some ⟨true,x.benefitEstimateCents,
                            x.moneyCents+x.noncashValueCents-x.benefitEstimateCents⟩) := by
  have h : 75 < (x.moneyCents+x.noncashValueCents+99)/100 ↔ 7500 < x.moneyCents+x.noncashValueCents := by omega
  simp [statement6115,noticeDue,coveredPayment,h];grind

structure Disclosure where
  payment : LinkedPayment
  writtenToDonorAtSolicitationOrReceipt : Bool
  explainedExcessValueLimit : Bool
  includedGoodFaithEstimate : Bool
  reasonableCauseShown : Bool
  deriving Repr,ToJson,FromJson

def deficient (x : Disclosure) :=
  (statement6115 x.payment).isSome && !x.reasonableCauseShown &&
    !(x.writtenToDonorAtSolicitationOrReceipt && x.explainedExcessValueLimit && x.includedGoodFaithEstimate)

theorem per_contribution_failure (x : Disclosure) :
    deficient x ↔ coveredPayment x.payment ∧ ¬x.reasonableCauseShown ∧
     (¬x.writtenToDonorAtSolicitationOrReceipt ∨ ¬x.explainedExcessValueLimit ∨ ¬x.includedGoodFaithEstimate) := by
  have h := (gross_before_estimate x.payment (statement6115 x.payment)).mp rfl
  simp [deficient];grind

/-- Each row groups identical findings for distinct contributions in ONE
    fundraising event or mailing. -/
abbrev EventDonations := List (Disclosure × Nat)
def eventPenalty (xs : EventDonations) :=
  penaltyForOneEvent ((xs.map fun p => if deficient p.1 then p.2 else 0).sum)

theorem cap_per_event (xs : EventDonations) (v : Nat) :
    some (eventPenalty xs)=some v ↔
      let count := ((xs.filter fun p => deficient p.1).map Prod.snd).sum
      (count≤500 → v=count*10) ∧ (500<count → v=5000) := by
  have h : (xs.map fun p => if deficient p.1 then p.2 else 0).sum =
         ((xs.filter fun p => deficient p.1).map Prod.snd).sum := by
    induction xs with
    | nil => rfl
    | cons p xs ih => cases g : deficient p.1 <;> simp [g,ih]
  simp only [eventPenalty,penaltyForOneEvent,h,Option.some.injEq]
  omega

def dinner (addCents : Nat) : LinkedPayment := ⟨true,true,false,false,7000,500+addCents,3200⟩
def dinnerEvent (guests : Nat) : EventDonations :=
  let absent := Disclosure.mk (dinner 1) false false false false
  [(absent,guests),({absent with reasonableCauseShown := true},20),({absent with payment := dinner 0},15)]
end TaxLaw.AnnualTaxLaw
