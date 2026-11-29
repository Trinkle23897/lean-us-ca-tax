import TaxLaw.ClaimExamples
import TaxLaw.ResidencyFlow
import TaxLaw.BusinessDays
namespace TaxLaw.Assess
open Lean
open California (Date)
structure Days where
  first : Date
  last : Date
  deriving DecidableEq,Repr,ToJson,FromJson
def Days.valid (v : Days) := v.first.valid && v.last.valid && civilDay v.first ≤ civilDay v.last
def Days.count (v : Days) := civilDay v.last + 1 - civilDay v.first
def Days.includes (b a : Days) :=
  civilDay b.first ≤ civilDay a.first && civilDay a.last ≤ civilDay b.last
-- Inclusive, disjoint date spans. Split return visits at year end.
def orderedVisits (after : Nat) : List Days → Bool
 | [] => true
 | r::rs => r.valid && after ≤ civilDay r.first && orderedVisits (civilDay r.last+1) rs
theorem no_overlapping_visits (a : Nat) (vs : List Days) (yes : orderedVisits a vs) :
   (∀ r ∈ vs, a ≤ civilDay r.first ∧ civilDay r.first ≤ civilDay r.last) ∧
    vs.Pairwise (fun p q => civilDay p.last < civilDay q.first) := by
  induction vs generalizing a with
  | nil => simp
  | cons h t ih =>
    simp only [orderedVisits,Bool.and_eq_true,decide_eq_true_eq,Days.valid] at yes
    obtain ⟨lower,ordered⟩ := ih _ yes.2
    simp only [List.forall_mem_cons,List.pairwise_cons]
    grind
structure TaxYear where
  year : Nat
  allReturnVisits : List Days
  personalIntangibleIncomeCents : Int
  deriving Repr,ToJson,FromJson
def TaxYear.annual (v : TaxYear) : Residency.Annual :=
  ⟨v.year,(v.allReturnVisits.map Days.count).sum,v.personalIntangibleIncomeCents⟩
structure Absence where
  span : Days
  principalPurposeAvoidingTax : Bool
  oneContinuousContractOrAccompanimentExceptListedVisits : Bool
  allYears : List TaxYear
  deriving Repr,ToJson,FromJson
def Absence.interval (x : Absence) : Residency.Interval :=
  ⟨x.span.first.year,x.span.last.year,x.span.count,x.principalPurposeAvoidingTax,
     x.allYears.map TaxYear.annual⟩
def recorded (x : Absence) (y : TaxYear) :=
  orderedVisits 0 y.allReturnVisits && y.allReturnVisits.all (fun a =>
    a.first.year == y.year && a.last.year == y.year &&
    civilDay x.span.first < civilDay a.first && civilDay a.last < civilDay x.span.last)
def completeAbsence (x : Absence) :=
  x.span.valid && x.oneContinuousContractOrAccompanimentExceptListedVisits &&
  x.allYears.all (recorded x) && Residency.completeInterval 2025 x.interval
def usable (x : Absence) := completeAbsence x && Residency.within 2025 x.interval
def Uninterrupted (x : Absence) :=
    completeAbsence x ∧ x.span.count ≥ 546 ∧ ¬x.principalPurposeAvoidingTax ∧
      ∀ y ∈ x.allYears, (y.allReturnVisits.map Days.count).sum ≤ 45 ∧
          y.personalIntangibleIncomeCents ≤ 20000000
theorem all_calendar_years (x : Absence) : usable x ↔ Uninterrupted x := by
  simp [usable,Residency.every_year,Uninterrupted,TaxYear.annual,completeAbsence,Absence.interval];grind
theorem single_contract (absences : List Absence) (short : ∀ i ∈ absences, i.span.count < 546) :
    absences.any usable = false := by
  cases k : absences.any usable
  · rfl
  · obtain ⟨i,m,h⟩ := List.any_eq_true.mp k
    have := ((all_calendar_years i).mp h).2.1
    have := short i m
    omega
end TaxLaw.Assess
