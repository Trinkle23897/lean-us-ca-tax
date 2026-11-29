import TaxLaw.SingleGroupAllowance
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
structure PendingRate where
    subjectTo23186 : Bool
    filing : Delivered
    determined : Date
    statutoryMaximumBps : Nat
    eventualBps : Nat
    ordinaryBps : Nat
    computed23332AtMaximum : Nat
    computedAtEventual : Nat
    computedAtOrdinary : Nat
    deriving Repr,ToJson,FromJson
structure Adjustment where
    payAtMaximum : Nat
    chapter6Refund : Option (Nat × Date)
    chapter4SecondInstallmentOnDemand : Nat
    deriving Repr,ToJson,DecidableEq
def rateEvidence (q : PendingRate) :=
   datesOrdered q.filing && q.determined.valid &&
     q.ordinaryBps ≤ q.eventualBps && q.eventualBps ≤ q.statutoryMaximumBps &&
     q.computedAtOrdinary ≤ q.computedAtEventual && q.computedAtEventual ≤ q.computed23332AtMaximum &&
     (q.ordinaryBps != q.eventualBps || q.computedAtOrdinary == q.computedAtEventual) &&
     (q.eventualBps != q.statutoryMaximumBps || q.computedAtEventual == q.computed23332AtMaximum)
def trueUp (q : PendingRate) : Option (Option Adjustment) :=
  if !rateEvidence q then none else
  if q.subjectTo23186 && (formalEnd q.filing).any (fun d => d.stamp < q.determined.stamp) then
    some (some ⟨q.computed23332AtMaximum,
      if q.eventualBps < q.statutoryMaximumBps then
        some (q.computed23332AtMaximum-q.computedAtEventual,California.Statute.plusDays 30 q.determined)
      else none, q.computedAtEventual-q.computedAtOrdinary⟩)
  else some none
def MaxUntilKnown (q : PendingRate) (v : Option Adjustment) :=
   let stillOpen := q.subjectTo23186 ∧ ∃ d, EndsOn q.filing d ∧ d.stamp < q.determined.stamp
   rateEvidence q ∧ match v with
    | none => ¬stillOpen
    | some x => stillOpen ∧ x.payAtMaximum = q.computed23332AtMaximum ∧
       x.chapter4SecondInstallmentOnDemand + q.computedAtOrdinary = q.computedAtEventual ∧
       x.chapter6Refund = if q.eventualBps < q.statutoryMaximumBps then
           some (x.payAtMaximum-q.computedAtEventual,California.Statute.plusDays 30 q.determined) else none
theorem maximum_pending_rate (q : PendingRate) (v : Option Adjustment) :
    trueUp q = some v ↔ MaxUntilKnown q v := by
  have le (p : rateEvidence q) : q.computedAtOrdinary ≤ q.computedAtEventual := by
    simp [rateEvidence] at p;grind
  simp only [trueUp,MaxUntilKnown,←filing_not_delivery]
  cases v with
  | none => cases formalEnd q.filing <;> simp
  | some r => cases r; cases formalEnd q.filing <;> simp;grind
structure Designation where
    returnUnder18601 : Bool
    designatedInRightPlaceOnForm : Bool
    finalAsResultOfDissolutionOrWithdrawal : Bool
    deriving Repr,ToJson,FromJson
def advise (d : Designation) :=
    d.returnUnder18601 && d.designatedInRightPlaceOnForm && d.finalAsResultOfDissolutionOrWithdrawal
theorem deemed_request_and_duty_to_explain_all_documents (d : Designation) (v : Bool) :
   some (advise d) = some v ↔
      (v ↔ d.returnUnder18601 ∧ d.designatedInRightPlaceOnForm ∧ d.finalAsResultOfDissolutionOrWithdrawal) := by
  cases v <;> simp [advise,and_assoc]
-- The cited 23183(d) is absent from the pinned version. Preserve
-- the reference. It does not authorize inventing a calculation.
structure Stopping where
   kind : Kind
   ceases : Bool
   dissolvesOrWithdraws : Bool
   deriving Repr,ToJson,FromJson
def requiredReview := ["23183(b)","23183(d) missing from snapshot","23183.1","23183.2"]
def reviewFinance (t : Stopping) :=
   if classify t.kind == .financing && (t.ceases || t.dissolvesOrWithdraws) then requiredReview else []
theorem closing_finance (t : Stopping) (ref : List String) :
    some (reviewFinance t) = some ref ↔
    let applies := IsIndustry t.kind .financing ∧ (t.ceases ∨ t.dissolvesOrWithdraws)
    (applies ∧ ref = requiredReview) ∨ (¬applies ∧ ref = []) := by
   simp only [reviewFinance,←classified_as];grind
end TaxLaw.EnterpriseLaw
