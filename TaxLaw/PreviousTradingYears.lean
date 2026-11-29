import TaxLaw.WhatEntersNinetyPercent
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (QualificationYear Predecessor)
structure Past where
 sincePublicOfFirmOrPredecessor : Nat
 taxYearBegins : Nat
 grossYearsIncludingPredecessors : List (Nat × QualificationYear)
 yearInventoryCompleteIncludingShortYears : Bool
 deriving Repr,ToJson,FromJson
abbrev inHistory (q : Past) (p : Nat × QualificationYear) :=
    max 1988 q.sincePublicOfFirmOrPredecessor ≤ p.1
def meaningful (y : QualificationYear) :=
 y.gross>0 && y.qualifying≤y.gross
def pastOK (p : Past) :=
 if !p.yearInventoryCompleteIncludingShortYears || p.taxYearBegins<p.sincePublicOfFirmOrPredecessor ||
    !p.grossYearsIncludingPredecessors.all (fun r => r.1≤p.taxYearBegins &&
      (!decide (inHistory p r) || meaningful r.2)) then none
 else some (p.grossYearsIncludingPredecessors.all (fun r =>
    !decide (inHistory p r) || Conform.safeYear r.2))
def Satisfied (s : QualificationYear) :=
  (s.gross>0 ∧ 90*s.gross≤100*s.qualifying) ∨
      (s.inadvertentFinding ∧ s.curedInReasonableTime ∧ s.agreedAdjustmentOrPayment)
theorem ninety_or_cured (y : QualificationYear) :
  Conform.safeYear y=true ↔ Satisfied y := by
    simp [Conform.safeYear,Conform.passes90,Satisfied,and_assoc];grind
theorem qualifying_history (p : Past) (v : Bool) :
   pastOK p=some v ↔ p.yearInventoryCompleteIncludingShortYears ∧
    p.sincePublicOfFirmOrPredecessor≤p.taxYearBegins ∧
    (∀ r∈p.grossYearsIncludingPredecessors, r.1≤p.taxYearBegins ∧
       (inHistory p r → meaningful r.2)) ∧
    (v=true ↔ ∀ r∈p.grossYearsIncludingPredecessors,inHistory p r → Satisfied r.2) := by
   have a (r : Nat × QualificationYear) (flag : Bool) :
      (!decide (inHistory p r) || flag)=true ↔ (inHistory p r → flag) := by simp;grind
   unfold pastOK
   simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
   split
   · simp_all;grind
   · rw [Option.some.injEq,Bool.eq_iff_iff]
     simp only [List.all_eq_true,a,ninety_or_cured]
     grind

theorem elected_only (x : Predecessor) (v : Bool) :
 some (Conform.grandfather x)=some v ↔
   (v=true ↔ x.existing10211 ∧ x.neverCorporate1988Through1997EvenIgnoring90 ∧
     x.electedAndConsentedFirstYearAfter1997 ∧ ¬x.everRevoked ∧ ¬x.substantialNewLineSince1997) := by
 cases v <;>simp [Conform.grandfather,and_assoc]
end TaxLaw.ConstructionLaw
