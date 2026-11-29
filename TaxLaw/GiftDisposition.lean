import TaxLaw.SignedUse
import TaxLaw.AdvisedFunds
namespace TaxLaw.Sections
open Lean
open Charity
-- Caller supplies true last dates, not the anniversary itself.
structure Disposed where
  first : Nat
  sale : Nat
  endYear : Nat
  lastOfPeriod : Nat
  required6050L : DoneeRecords
  tangible : Bool
  doneeIdentifiedRelatedUse : Bool
  unrelatedUse : Bool
  claimedDeductionAllowed : Nat
  donorBasis : Nat

def subject6050L (r : DoneeRecords) :=
  r.deductionClaimed && !r.publiclyTraded && r.totalSimilarItems > 5000
def reportedProperty (p : Disposed) :=
  subject6050L p.required6050L && p.tangible && p.doneeIdentifiedRelatedUse
def applicableProperty (p : Disposed) :=
  reportedProperty p && p.claimedDeductionAllowed > p.donorBasis
def earlyDisposition (p : Disposed) := p.first ≤ p.sale && p.sale < p.endYear
def tangibleGainReduction (ca : Bool) (p : Disposed) (statement : Signed) :=
  -- §170(e)(1)(B)(i)(II) expressly disregards §170(e)(7)(C)(ii).
  -- §24357.1(c)(2) does not expressly disregard (d)(2)(B).
  let applicable := if ca then applicableProperty p else reportedProperty p
  p.tangible && (p.unrelatedUse || (applicable && earlyDisposition p &&
    !preserves ca statement))
def restoredIncome (ca : Bool) (p : Disposed) (statement : Signed) :=
  recapture (applicableProperty p) (p.endYear < p.sale && p.sale < p.lastOfPeriod)
     (preserves ca statement) p.claimedDeductionAllowed p.donorBasis

theorem interval (ca : Bool) (p : Disposed) (s : Signed) :
    (restoredIncome ca p s > 0 ↔
       applicableProperty p ∧ p.endYear < p.sale ∧ p.sale < p.lastOfPeriod ∧ ¬preserves ca s) ∧
    (p.sale = p.endYear → restoredIncome ca p s = 0 ∧ !earlyDisposition p) ∧
    (p.claimedDeductionAllowed ≤ p.donorBasis → restoredIncome ca p s = 0) := by
  unfold restoredIncome earlyDisposition applicableProperty recapture
  grind

theorem earlier_disregards_cap (p : Disposed) (s : Signed)
    (early : earlyDisposition p) (related : reportedProperty p)
    (received : ¬p.unrelatedUse) (noCertificate : ¬preserves false s)
    (under : p.claimedDeductionAllowed ≤ p.donorBasis) :
    tangibleGainReduction false p s ∧ !tangibleGainReduction true p s := by
  simp [tangibleGainReduction,applicableProperty,early,related,received,noCertificate]
  unfold reportedProperty at related; grind

theorem value_restored (p : Disposed) (s : Signed) (due : 0 < restoredIncome false p s) :
    Lists.read (.quantity .excessIfAny) [167,168]
      (Lists.pair 167 168 p.claimedDeductionAllowed p.donorBasis) =
       .resolved (.amount ⟨restoredIncome false p s,1⟩) := by
  simp [Lists.read,Lists.select,Lists.amount,Lists.pair,Lists.Values.positions,Lists.Operator.arityOk]
  unfold restoredIncome recapture at *; grind

-- Income inclusion and the separate statutory duty to report.
-- Procedural exceptions to Form 8282 remain a separate question.
theorem distinct_duties (r : DoneeRecords) :
    (report6050L r).1 = (subject6050L r && r.disposedWithinThreeYears) ∧
    ((report6050L r).2.2.2 ↔ (report6050L r).1 ∨ r.qualifiedIPDoneeYearIntersectsTenYears) ∧
    (r.totalSimilarItems ≤ 5000 → !(report6050L r).1) := by
  simp [report6050L,subject6050L]; grind

theorem ordinary_cap_prevents_inclusion (p : Disposed) (s : Signed) (fmv : Nat)
    (limit : p.claimedDeductionAllowed ≤ stateCorporationProperty fmv p.donorBasis) :
    restoredIncome true p s = 0 :=
  (interval true p s).2.2 (by unfold stateCorporationProperty at limit; omega)
end TaxLaw.Sections
