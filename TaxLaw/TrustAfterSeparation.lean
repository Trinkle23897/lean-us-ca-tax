import TaxLaw.FuneralInterestTax
import TaxLaw.Alimony
namespace TaxLaw.FiduciaryLaw
open Lean
/-- Former §682(a) applies only to income payable to the other
    spouse that would otherwise be included by the grantor spouse.
    Include only that stream. Relationship and minor-child earmarks
    come from the decree or written agreement, not a §71 cash test. -/
inductive Separation where
  | divorcedByDecree | legallySeparatedByDecree | apartUnderWrittenAgreement | other
  deriving Repr, DecidableEq, FromJson, ToJson

structure TrustSupport where
  relation : Separation
  instrument : Alimony.Instrument
  day : California.Date
  eligibleStream : Nat
  fixedForMinorChildren : Nat
  deriving Repr, ToJson, FromJson

def validSupportDates (x : TrustSupport) :=
  x.instrument.executed.valid && x.day.valid && x.instrument.executed.stamp ≤ x.day.stamp &&
   x.instrument.revisions.all (fun r => r.modified.valid && x.instrument.executed.stamp ≤ r.modified.stamp)

def spouseIncluded (ca : Bool) (s : TrustSupport) :=
  s.relation != .other && s.instrument.document != .other && Alimony.old s.instrument ca s.day

structure Income682 where
  priorVersionGoverns : Bool
  recipientAsBeneficiary : Nat
  remainsWithOtherSpouse : Nat
  deriving Repr, ToJson, DecidableEq

def underFormer682 (ca : Bool) (s : TrustSupport) : Option Income682 :=
  if !validSupportDates s then none else
  let old := spouseIncluded ca s
  let pass := if old then s.eligibleStream - s.fixedForMinorChildren else 0
  some ⟨old,pass,s.eligibleStream-pass⟩

def Governs682 (ca : Bool) (x : TrustSupport) :=
  x.relation ≠ .other ∧ x.instrument.document ≠ .other ∧
  x.instrument.executed.stamp ≤ (if ca then 20251231 else 20181231) ∧
  ¬Alimony.elected x.instrument ca x.day

theorem priority_for_support (ca : Bool) (s : TrustSupport) (v : Income682) :
    underFormer682 ca s=some v ↔ validSupportDates s ∧
      (v.priorVersionGoverns ↔ Governs682 ca s) ∧
      (v.priorVersionGoverns → v.remainsWithOtherSpouse=min s.eligibleStream s.fixedForMinorChildren) ∧
      (¬v.priorVersionGoverns → v.recipientAsBeneficiary=0) ∧
      v.recipientAsBeneficiary+v.remainsWithOtherSpouse=s.eligibleStream := by
  by_cases ok : validSupportDates s
  · have dates : s.instrument.executed.stamp ≤ s.day.stamp := by simp [validSupportDates] at ok; grind
    have gate : spouseIncluded ca s ↔ Governs682 ca s := by
      cases ca <;> simp [spouseIncluded, Alimony.old, Governs682, Alimony.cutoff, dates, and_assoc]
    cases v
    simp [underFormer682,ok,←gate]
    grind
  · simp [underFormer682,ok]

def trustDecree (year : Nat) : TrustSupport :=
  ⟨.divorcedByDecree,⟨⟨year,1,1⟩,.decreeOrIncident,[]⟩,⟨2025,12,15⟩,12000,4000⟩

theorem same_former_text_different_year :
    underFormer682 false (trustDecree 2018)=some ⟨true,8000,4000⟩ ∧
    underFormer682 false (trustDecree 2019)=some ⟨false,0,12000⟩ ∧
    underFormer682 true (trustDecree 2019)=some ⟨true,8000,4000⟩ ∧
    underFormer682 true {trustDecree 2019 with eligibleStream:=3000}=some ⟨true,0,3000⟩ := by
  decide +kernel
end TaxLaw.FiduciaryLaw
