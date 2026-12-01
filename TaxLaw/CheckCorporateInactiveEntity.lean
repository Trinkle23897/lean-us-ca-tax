import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.Procedure

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

inductive EntityAbatement where
  | domesticCorporationsCodeDivision1 | domesticLLCTitle26 | other
  deriving DecidableEq, Repr, ToJson, FromJson

/-- One taxable period. The amount fields exclude all additions from
  audits. Those additions and excluded taxes go only in otherDebts. -/
structure EndedEntity where
  subject : EntityAbatement
  previouslyActiveForGain : Bool
  missingPreCessationReturns18601or18633or18633_5 : Nat
  writtenRequest : Bool
  perjuryCertificationOfInactivityCessationAndNoAssets : Bool
  activeForGainInPeriod : Bool
  cessationAndNoAssetsEstablishedAtFiling : Bool
  dissolvedCorporationWithSOS : Bool
  cancelledLLCWithSOS : Bool
  annualOrMinimumLevy : Nat
  unpaid17941or23153 : Nat
  unpaidAssociatedInterestPenaltiesAnd19141 : Nat
  otherDebts : Nat
  deriving Repr,ToJson,FromJson

def domesticEnding (x : EndedEntity) :=
  match x.subject with
  | .domesticCorporationsCodeDivision1 => x.dissolvedCorporationWithSOS
  | .domesticLLCTitle26 => x.cancelledLLCWithSOS
  | .other => false

def qualifiedIdle (x : EndedEntity) :=
  domesticEnding x && (!x.previouslyActiveForGain || x.missingPreCessationReturns18601or18633or18633_5 == 0) &&
  x.writtenRequest && x.perjuryCertificationOfInactivityCessationAndNoAssets && !x.activeForGainInPeriod &&
  x.cessationAndNoAssetsEstablishedAtFiling

def InactiveEnding (x : EndedEntity) :=
  x.writtenRequest ∧ x.cessationAndNoAssetsEstablishedAtFiling ∧
  (x.previouslyActiveForGain → x.missingPreCessationReturns18601or18633or18633_5 = 0) ∧
  ¬x.activeForGainInPeriod ∧ x.perjuryCertificationOfInactivityCessationAndNoAssets ∧
  ((x.subject = .domesticCorporationsCodeDivision1 ∧ x.dissolvedCorporationWithSOS) ∨
   (x.subject = .domesticLLCTitle26 ∧ x.cancelledLLCWithSOS))

theorem dissolution_before_abatement (x : EndedEntity) :
    qualifiedIdle x ↔ InactiveEnding x := by
  cases h : x.subject <;> simp [qualifiedIdle,InactiveEnding,domesticEnding,h] <;> grind

structure InactiveRelief where
  ftbMayAbate : Bool
  maximumTaxAbatable : Nat
  maximumInterestAndPenalties : Nat
  minimumRemaining : Nat
  ftbMayPrescribeRegulationsOutsideGov11340Chapter : Bool
  deriving Repr,ToJson,DecidableEq

def inactiveLimit (x : EndedEntity) : InactiveRelief :=
  let permitted := qualifiedIdle x
  let t := if permitted then min x.annualOrMinimumLevy x.unpaid17941or23153 else 0
  let p := if permitted then x.unpaidAssociatedInterestPenaltiesAnd19141 else 0
  ⟨permitted,t,p,x.otherDebts+(x.unpaid17941or23153-t)+(x.unpaidAssociatedInterestPenaltiesAnd19141-p),true⟩

def MayAbate (x : EndedEntity) (v : InactiveRelief) :=
  (v.ftbMayAbate ↔ InactiveEnding x) ∧ v.ftbMayPrescribeRegulationsOutsideGov11340Chapter ∧
  v.minimumRemaining + v.maximumTaxAbatable + v.maximumInterestAndPenalties =
    x.otherDebts + x.unpaidAssociatedInterestPenaltiesAnd19141 + x.unpaid17941or23153 ∧
  ((¬v.ftbMayAbate ∧ v.maximumTaxAbatable + v.maximumInterestAndPenalties = 0) ∨
   (v.ftbMayAbate ∧ v.maximumTaxAbatable ≤ x.unpaid17941or23153 ∧
     v.maximumTaxAbatable ≤ x.annualOrMinimumLevy ∧
     (v.maximumTaxAbatable=x.unpaid17941or23153 ∨ v.maximumTaxAbatable=x.annualOrMinimumLevy) ∧
     v.maximumInterestAndPenalties=x.unpaidAssociatedInterestPenaltiesAnd19141))

theorem cap_on_discretion (x : EndedEntity) (v : InactiveRelief) :
    some (inactiveLimit x) = some v ↔ MayAbate x v := by
  cases v
  cases h : qualifiedIdle x <;>
    simp [MayAbate,←dissolution_before_abatement,inactiveLimit,h] <;> grind

def entityClosing := established "营业终止资料" cap_on_discretion
  ⟨.domesticLLCTitle26,true,0,true,true,false,true,false,true,80000,80000,19000,120000⟩

structure PastAbatement where
  domesticType : EntityAbatement
  qualifiedAndDissolvedOrCancelledUnder23310 : Bool
  continuesTransactionsForPecuniaryGain : Bool
  retainsUndisclosedAssets : Bool
  taxActuallyAbatedCents : Nat
  interestAndPenaltiesActuallyAbatedCents : Nat
  originalPaymentDeadlineWithoutExtensions : Date
  abatedOn : Date
  statutory19101InterestForThatIntervalCents : Option Nat
  deriving Repr,ToJson,FromJson

def clawback (x : PastAbatement) :=
  x.domesticType != .other && x.qualifiedAndDissolvedOrCancelledUnder23310 &&
   (x.continuesTransactionsForPecuniaryGain || x.retainsUndisclosedAssets)

def ReinstatedDebts (x : PastAbatement) :=
  (x.retainsUndisclosedAssets ∨ x.continuesTransactionsForPecuniaryGain) ∧
   (x.domesticType = .domesticCorporationsCodeDivision1 ∨ x.domesticType = .domesticLLCTitle26) ∧
   x.qualifiedAndDissolvedOrCancelledUnder23310

theorem post_end_events (x : PastAbatement) : clawback x ↔ ReinstatedDebts x := by
  cases h : x.domesticType <;> simp [clawback,ReinstatedDebts,h] <;> grind

structure Restitution where
  dueImmediatelyInCents : Nat
  additionalPenaltyWithInterestInHalfCents : Nat
  cumulativeWithParts10_10_2And11 : Bool
  assessmentAndCollectionOutsideArticle19031 : Bool
  deriving Repr,ToJson,DecidableEq

def restoredDebts (x : PastAbatement) (charge : Nat) : Restitution :=
  ⟨x.taxActuallyAbatedCents+x.interestAndPenaltiesActuallyAbatedCents,x.taxActuallyAbatedCents+2*charge,true,true⟩

def CorrectRecovery (x : PastAbatement) (v : Restitution) :=
  v.cumulativeWithParts10_10_2And11 ∧ v.assessmentAndCollectionOutsideArticle19031 ∧
  v.dueImmediatelyInCents = x.interestAndPenaltiesActuallyAbatedCents+x.taxActuallyAbatedCents ∧
  ∃ i, x.statutory19101InterestForThatIntervalCents = some i ∧
    v.additionalPenaltyWithInterestInHalfCents = 2*i+x.taxActuallyAbatedCents

theorem half_plus_interest (x : PastAbatement) (v : Restitution) :
    x.statutory19101InterestForThatIntervalCents.map (restoredDebts x) = some v ↔ CorrectRecovery x v := by
  cases v
  cases h : x.statutory19101InterestForThatIntervalCents <;> simp [CorrectRecovery,restoredDebts,h] <;> grind

def recoveryDates (x : PastAbatement) :=
  x.abatedOn.valid && x.originalPaymentDeadlineWithoutExtensions.valid &&
    x.originalPaymentDeadlineWithoutExtensions.stamp ≤ x.abatedOn.stamp

def interestGap := "核对原付款日、减免日及 §19101 对该期间的计息额"

def restoreLiability (x : PastAbatement) : Outcome Restitution :=
  if clawback x then requireFacts (recoveryDates x) interestGap
    (finding interestGap (x.statutory19101InterestForThatIntervalCents.map (restoredDebts x))) else .outside

def RecoverAfterAbatement (x : PastAbatement) (y : Outcome Restitution) :=
  (ReinstatedDebts x ∧ Supported (recoveryDates x) interestGap (Finding interestGap (CorrectRecovery x) y) y) ∨
  (¬ReinstatedDebts x ∧ y = .outside)

theorem recovery_after_abatement (x : PastAbatement) (y : Outcome Restitution) :
    restoreLiability x = y ↔ RecoverAfterAbatement x y := by
  simp only [RecoverAfterAbatement,restoreLiability,←post_end_events]
  cases clawback x
  · simpa using (eq_comm (a := (Outcome.outside : Outcome Restitution)) (b := y))
  · simp only [true_and,not_true_eq_false,false_and,or_false,ite_true]
    exact supported Iff.rfl (found (half_plus_interest x) y)

def recoveredAbatement := rule RecoverAfterAbatement restoreLiability recovery_after_abatement
  ⟨.domesticCorporationsCodeDivision1,true,false,true,80000,7500,⟨2024,4,15⟩,⟨2025,5,7⟩,some 2997⟩
end TaxLaw.CheckCorporate
