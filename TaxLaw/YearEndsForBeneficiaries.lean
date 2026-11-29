import TaxLaw.BeneficiaryIncomeReturn
namespace TaxLaw.FiduciaryLaw
open Lean
open California (Date)

/-- The mandate under §644 alone. Some trusts are treated under
    a different regime, e.g. a qualified trust elected into an estate. -/
structure CalendarFacts where
  isTrustForSubtitleA : Bool
  exempt501a : Bool
  nonexemptCharitable4947a1 : Bool
  deriving Repr, ToJson, FromJson

def mandated (f : CalendarFacts) :=
  f.isTrustForSubtitleA && !(f.exempt501a || f.nonexemptCharitable4947a1)

theorem trust_year_exceptions (f : CalendarFacts) (v : Bool) :
    some (mandated f)=some v ↔
    (v ↔ f.isTrustForSubtitleA ∧ ¬f.exempt501a ∧ ¬f.nonexemptCharitable4947a1) := by
  cases v <;> simp [mandated] <;> grind

/-- An already determined beneficiary inclusion for one trust or
    estate year, §§652(c), 662(c). Short years are possible. -/
structure Closing where
  fiduciaryEnd : Date
  beneficiaryStart : Date
  beneficiaryEnd : Date
  inclusion : Nat
  deriving Repr, ToJson, FromJson

def fitsYear (x : Closing) :=
  x.beneficiaryStart.stamp ≤ x.fiduciaryEnd.stamp ∧
  x.fiduciaryEnd.stamp ≤ x.beneficiaryEnd.stamp

def incomeInYear (x : Closing) : Option Nat :=
  if x.fiduciaryEnd.valid && x.beneficiaryStart.valid && x.beneficiaryEnd.valid &&
    x.beneficiaryStart.stamp ≤ x.beneficiaryEnd.stamp then
    some (if x.fiduciaryEnd.stamp < x.beneficiaryStart.stamp ||
             x.fiduciaryEnd.stamp > x.beneficiaryEnd.stamp then 0 else x.inclusion)
  else none

theorem ends_with_or_within (x : Closing) (v : Nat) :
    incomeInYear x=some v ↔ x.fiduciaryEnd.valid ∧ x.beneficiaryStart.valid ∧
      x.beneficiaryEnd.valid ∧ x.beneficiaryStart.stamp ≤ x.beneficiaryEnd.stamp ∧
      (fitsYear x → v=x.inclusion) ∧ (¬fitsYear x → v=0) := by
  simp [incomeInYear, fitsYear]
  grind

theorem short_years_disjoint (x y : Closing) (same : x.fiduciaryEnd=y.fiduciaryEnd)
    (before : x.beneficiaryEnd.stamp < y.beneficiaryStart.stamp)
    (a b : Nat) (r : incomeInYear x=some a) (s : incomeInYear y=some b) :
    a=0 ∨ b=0 := by
  have i := (ends_with_or_within x _).mp r
  have j := (ends_with_or_within y _).mp s
  unfold fitsYear at i j; grind

def shortYear (d : Date) : Closing := ⟨d,⟨2025,7,1⟩,⟨2025,12,31⟩,8000⟩
end TaxLaw.FiduciaryLaw
