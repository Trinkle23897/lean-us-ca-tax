import TaxLaw.CheckCaliforniaHazardousNotice
import TaxLaw.Home

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California


inductive FilmSection where
  | s23685 | s23695 | s23698AtJanuary2025 | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive FilmRecipient where
  | directCorporateOwner | indirectCorporateOwner
  | corporateAffiliateOfOwnerUnderCreditSection | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure FilmAssignment where
  assessment : Date
  taxYearBegan : Date
  originalOrOtherTimelyClaimFiled : Date
  actualFilingDeadline : Date
  sectionOfCredit : FilmSection
  recipient : FilmRecipient
  generatorIsAnLLC : Bool
  members : Nat
  disregarded : Bool
  allowedCreditCents : Nat
  assignedAndClaimedCents : Nat
  generatorTaxLiabilityCents : Nat
  regardedAsQualifiedTaxpayer : Bool
  deriving Repr, ToJson, FromJson

def datedCredit (x : FilmAssignment) : Bool :=
  if x.assessment.stamp < 20250703 then false
  else if x.assessment.year == 2025 then
    (x.sectionOfCredit == .s23685 || x.sectionOfCredit == .s23695) &&
      x.originalOrOtherTimelyClaimFiled.stamp ≤ 20250101
  else x.sectionOfCredit != .other && x.taxYearBegan.stamp ≤ 20250101

def actsOnFilmCredit (x : FilmAssignment) : Prop :=
  20250703 ≤ x.assessment.stamp ∧
    ((x.assessment.year = 2025 ∧ x.originalOrOtherTimelyClaimFiled.stamp ≤ 20250101 ∧
      (x.sectionOfCredit = .s23685 ∨ x.sectionOfCredit = .s23695)) ∨
     (x.assessment.year ≠ 2025 ∧ x.taxYearBegan.stamp ≤ 20250101 ∧ x.sectionOfCredit ≠ .other))

theorem filmDates_agree (x : FilmAssignment) : datedCredit x ↔ actsOnFilmCredit x := by
  simp [datedCredit,actsOnFilmCredit]; grind

structure DisregardedObjections where
  centsProtectedFromTwoGrounds : Nat
  disregardFailureOfQualifiedStatus : Bool
  disregardCreditNotExceedingLiability : Bool
  deriving Repr, ToJson, DecidableEq

def assignmentDates (x : FilmAssignment) : Bool :=
  x.taxYearBegan.valid && x.actualFilingDeadline.valid && x.assessment.valid &&
    x.originalOrOtherTimelyClaimFiled.valid && x.taxYearBegan.stamp ≤ x.originalOrOtherTimelyClaimFiled.stamp &&
    x.originalOrOtherTimelyClaimFiled.stamp ≤ x.assessment.stamp && x.assignedAndClaimedCents ≤ x.allowedCreditCents

def filmRun (x : FilmAssignment) : Outcome DisregardedObjections :=
  recordWhen (datedCredit x && x.generatorIsAnLLC && x.members == 1 && x.disregarded &&
    x.recipient != .other && x.assignedAndClaimedCents > 0 &&
    x.originalOrOtherTimelyClaimFiled.stamp ≤ x.actualFilingDeadline.stamp)
    (assignmentDates x) "Supply the tax year, timely return, credit amount and determination date."
    ⟨x.assignedAndClaimedCents,!x.regardedAsQualifiedTaxpayer,x.allowedCreditCents ≤ x.generatorTaxLiabilityCents⟩

def filmLaw (x : FilmAssignment) : Outcome DisregardedObjections → Prop :=
  recordLaw (x.disregarded ∧ x.members = 1 ∧ x.generatorIsAnLLC ∧ x.recipient ≠ .other ∧
    x.originalOrOtherTimelyClaimFiled.stamp ≤ x.actualFilingDeadline.stamp ∧
    0 < x.assignedAndClaimedCents ∧ actsOnFilmCredit x)
    (assignmentDates x) "Supply the tax year, timely return, credit amount and determination date." fun a =>
    a.centsProtectedFromTwoGrounds = x.assignedAndClaimedCents ∧
    (a.disregardFailureOfQualifiedStatus ↔ ¬x.regardedAsQualifiedTaxpayer) ∧
    (a.disregardCreditNotExceedingLiability ↔ x.generatorTaxLiabilityCents ≥ x.allowedCreditCents)

theorem film_agrees (x : FilmAssignment) (y : Outcome DisregardedObjections) :
    filmRun x = y ↔ filmLaw x y := by
  apply record_agrees
  · simp [filmDates_agree]; grind
  · rfl
  · rintro ⟨n,q,d⟩
    simp only [DisregardedObjections.mk.injEq]
    rw [bool_equivalence _ q, bool_equivalence _ d]
    simp
    grind

def screenLLC : FilmAssignment :=
  ⟨⟨2026,7,1⟩,⟨2025,1,1⟩,⟨2026,4,15⟩,⟨2026,4,15⟩,.s23698AtJanuary2025,.indirectCorporateOwner,
   true,1,true,800000,70000,800000,false⟩

def film : Rule := rule filmLaw filmRun film_agrees screenLLC

theorem assigned_on_original_2025_return :
    filmRun screenLLC = .ordinary ⟨70000,true,true⟩ ∧
    filmRun {screenLLC with taxYearBegan := ⟨2025,1,2⟩} = .outside ∧
    filmRun {screenLLC with originalOrOtherTimelyClaimFiled := ⟨2026,4,16⟩} = .outside ∧
    filmRun {screenLLC with sectionOfCredit := .other} = .outside := by decide +kernel

def prepaidRun (d : Date) : Outcome (Option Date) :=
  recordWhen (d.year ≥ 2025) d.valid "Supply the day of the local prepaid transaction."
    (if d.year == 2025 && d.stamp < 20251010 then some ⟨2026,1,1⟩ else if d.year ≤ 2030 then some ⟨2031,1,1⟩ else none)

def prepaidLaw (d : Date) : Outcome (Option Date) → Prop :=
  recordLaw (d.year ≥ 2025) d.valid "Supply the day of the local prepaid transaction." fun scheduledRepeal =>
    (d.year = 2025 ∧ d.stamp < 20251010 ∧ scheduledRepeal = some ⟨2026,1,1⟩) ∨
    ((d.year ≠ 2025 ∨ 20251010 ≤ d.stamp) ∧ d.year < 2031 ∧ scheduledRepeal = some ⟨2031,1,1⟩) ∨
    (2031 ≤ d.year ∧ scheduledRepeal = none)

theorem prepaid_agrees (d : Date) (y : Outcome (Option Date)) :
    prepaidRun d = y ↔ prepaidLaw d y := by
  apply record_agrees
  · simp
  · rfl
  · intro a
    simp
    grind

def prepaidLifetime : Rule := rule prepaidLaw prepaidRun prepaid_agrees ⟨2025,12,31⟩

theorem local_prepaid_continues :
    prepaidRun ⟨2025,10,9⟩ = .ordinary (some ⟨2026,1,1⟩) ∧
    prepaidRun ⟨2025,10,10⟩ = .ordinary (some ⟨2031,1,1⟩) ∧
    prepaidRun ⟨2026,1,1⟩ = .ordinary (some ⟨2031,1,1⟩) := by decide +kernel

end TaxLaw.CheckCalifornia.Amendment
