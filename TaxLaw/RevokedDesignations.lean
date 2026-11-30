import TaxLaw.DisqualifyingLobbyingTax
namespace TaxLaw.EntityIncomeLaw
open Lean
/-- Effect on the entity's taxes of a designation covered by §501(p)(2).
    The repeal day is the first day on which all the covered orders
    have been rescinded under the relevant law or orders. -/
structure Designations where
   within501p2 : Bool
   firstPublicationStamp : Nat
   allRescindedStamp : Option Nat
   taxEventStamp : Nat
   exemptionSuspendedForOneOrMorePeriods : Bool
   everyDesignationFoundErroneousByAuthority : Bool
   incomeTaxOverpaymentDueToError : Nat
   ordinaryClaimBarred : Bool
   claimedBeforeEndOfYearFromLastFinding : Bool
   challengeInRelevantTaxLiabilityProceedings : Bool
   deriving Repr,ToJson,FromJson

def during (q : Designations) :=
    q.within501p2 && max 20031111 q.firstPublicationStamp ≤ q.taxEventStamp &&
     !q.allRescindedStamp.any (·≤q.taxEventStamp)

def overpaid (q : Designations) :=
    q.within501p2 && q.exemptionSuspendedForOneOrMorePeriods &&
       q.everyDesignationFoundErroneousByAuthority && q.incomeTaxOverpaymentDueToError>0

inductive RefundPower where
   | none | mandatoryWithInterest (principal : Nat)
   | permittedDespiteBarWithInterest (principal : Nat)
   deriving Repr,ToJson,DecidableEq

def refundAuthority (q : Designations) : RefundPower :=
   if !overpaid q then .none else
    if !q.ordinaryClaimBarred then .mandatoryWithInterest q.incomeTaxOverpaymentDueToError
    else if q.claimedBeforeEndOfYearFromLastFinding then .permittedDespiteBarWithInterest q.incomeTaxOverpaymentDueToError
    else .none

structure OrderResult where
   exemptionAndApplicationSuspended : Bool
   cannotDeductContributionsUnderFederalTitle : Bool
   cannotDeductContributionsUnderRTCParts10and11 : Bool
   challengeOfDesignationPeriodDenialOrSuspensionBarredHere : Bool
   irsMustUpdateListAndPublishNotice : Bool
   creditOrRefund : RefundPower
   deriving Repr,ToJson,DecidableEq
def restrictions (ca : Bool) (x : Designations) : OrderResult :=
   ⟨during x,during x && !ca,during x && ca,
     x.within501p2 && x.challengeInRelevantTaxLiabilityProceedings,
     !ca && x.within501p2 && x.exemptionSuspendedForOneOrMorePeriods,refundAuthority x⟩

theorem period_after_publication (q : Designations) :
   during q ↔ q.within501p2 ∧ 20031111≤q.taxEventStamp ∧ q.firstPublicationStamp≤q.taxEventStamp ∧
     (∀ d,q.allRescindedStamp=some d → q.taxEventStamp<d) := by
   cases h : q.allRescindedStamp <;> simp [during,h] <;> grind

theorem suspension_and_recovery (ca : Bool) (x : Designations) (v : OrderResult) :
    some (restrictions ca x)=some v ↔
    v.exemptionAndApplicationSuspended=during x ∧
    (v.cannotDeductContributionsUnderFederalTitle ↔ ¬ca ∧ during x) ∧
    (v.cannotDeductContributionsUnderRTCParts10and11 ↔ ca ∧ during x) ∧
    (v.challengeOfDesignationPeriodDenialOrSuspensionBarredHere ↔
          x.within501p2 ∧ x.challengeInRelevantTaxLiabilityProceedings) ∧
    (v.irsMustUpdateListAndPublishNotice ↔ ¬ca ∧ x.within501p2 ∧ x.exemptionSuspendedForOneOrMorePeriods) ∧
    v.creditOrRefund=refundAuthority x := by
    cases v; cases ca <;> simp [restrictions] <;> grind

theorem overcome_claim_bar (x : Designations) (h : x.ordinaryClaimBarred) (n : Nat) :
    refundAuthority x = .permittedDespiteBarWithInterest n ↔
      x.within501p2 ∧ x.exemptionSuspendedForOneOrMorePeriods ∧
       x.everyDesignationFoundErroneousByAuthority ∧ x.claimedBeforeEndOfYearFromLastFinding ∧
       n=x.incomeTaxOverpaymentDueToError ∧ n>0 := by
    simp [refundAuthority,overpaid,h];grind

def afterRescission (timely : Bool) : Designations :=
   ⟨true,20030901,some 20250530,20250530,true,true,3200,true,timely,false⟩
end TaxLaw.EntityIncomeLaw
