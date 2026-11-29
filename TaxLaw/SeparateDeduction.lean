import California.Nominal
import TaxCode.Individual.B.Deductions

/-! §63(f) and the 2025 Form 1040 line 12d. Keep the other
    separate filer's facts out of the income and payroll household. -/
namespace TaxLaw.Definitions
open Lean California TaxCode.Individual

structure Vision where
  betterEyeWithCorrectionNumerator : Nat
  denominator : Nat
  widestFieldTenthsOfDegree : Nat
  deriving ToJson, FromJson, Repr

def blind (v : Vision) :=
  v.denominator > 0 && (10*v.betterEyeWithCorrectionNumerator ≤ v.denominator ||
    v.widestFieldTenthsOfDegree ≤ 200)

inductive Sight where
  | doesNotQualify
  | totallyBlind
  | measured (v : Vision) (certificateAvailable : Bool)
      (onlyCorrectionBeyondLimitsIsContactLensesToleratedBrieflyForMedicalReasons : Bool)
  deriving ToJson, FromJson, Repr

def sight : Sight → Bool
  | .doesNotQualify => false
  | .totallyBlind => true
  | .measured v _ brief => blind v || brief

def sightDocumented : Sight → Bool
  | .measured v cert brief =>
      v.denominator > 0 && v.widestFieldTenthsOfDegree ≤ 3600 && (!(blind v || brief) || cert)
  | _ => true

inductive IncomeStatus where
  | noIncome | excludedOnly | hasGross
  deriving ToJson, FromJson, Repr, DecidableEq

structure SeparateSpouse where
  born : Date
  died? : Option Date := none
  sightAtCloseOrDeath : Sight
  incomeAfterCommunityAllocation : IncomeStatus
  couldBeClaimedByAnother : Bool
  filingOwnReturn : Bool
  deriving ToJson, FromJson, Repr

def SeparateSpouse.close (s : SeparateSpouse) := s.died?.getD ⟨2025,12,31⟩
def SeparateSpouse.anniversary (s : SeparateSpouse) := {s.born with year := s.born.year + 65}

def SeparateSpouse.consistent (s : SeparateSpouse) :=
  s.born.valid && s.close.valid2025 && s.born.stamp ≤ s.close.stamp &&
    -- A leap-day birthday and a death at the disputed threshold need review.
    (s.anniversary.valid || s.close.stamp + 2 ≠ s.anniversary.stamp) &&
    sightDocumented s.sightAtCloseOrDeath

def SeparateSpouse.senior (s : SeparateSpouse) : Bool :=
  (Statute.tomorrow s.close).stamp ≥ s.anniversary.stamp

def SeparateSpouse.units (s : SeparateSpouse) : Nat :=
  (if s.senior then 1 else 0) + (if sight s.sightAtCloseOrDeath then 1 else 0)

-- §151(b) and Pub. 501 refer to gross income. The instructions for
-- the checkbox separately require no income and no separate filing.
def SeparateSpouse.section151 (s : SeparateSpouse) :=
  s.incomeAfterCommunityAllocation != .hasGross && !s.couldBeClaimedByAnother

def SeparateSpouse.line12d (s : SeparateSpouse) :=
  s.incomeAfterCommunityAllocation == .noIncome && !s.couldBeClaimedByAnother && !s.filingOwnReturn

def spouseExtra (status : Filing) (itemizing : Bool) (spouse : Option SeparateSpouse) : Int :=
  match spouse with
  | none => 0
  | some s =>
    if status == .mfs && !itemizing && s.section151 && s.line12d then
      s.units * B.additionalUnit status else 0

def validateSeparate (status : Filing) (items : Option Bool) (spouse : Option SeparateSpouse) :
    Except String Unit := do
  if let some s := spouse then
    if status != .mfs || !s.consistent then
      throw "Separate spouse requires MFS, valid dates and supported sight evidence"
    if items == some false && s.units > 0 && s.section151 != s.line12d then
      throw "Resolve IRC 151(b) and Form 1040 line 12d for this separate spouse"

theorem sight_standard (v : Vision) (valid : v.denominator > 0) :
    blind v = true ↔ 200*v.betterEyeWithCorrectionNumerator ≤ 20*v.denominator ∨
      v.widestFieldTenthsOfDegree ≤ 200 := by
  simp only [blind,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem contribution_exact (s : SeparateSpouse) (f : Filing) (it : Bool) :
    spouseExtra f it (some s) =
    if f = .mfs ∧ it = false ∧ s.incomeAfterCommunityAllocation = .noIncome ∧
        s.couldBeClaimedByAnother = false ∧ s.filingOwnReturn = false
      then (s.units : Int)*1600 else 0 := by
  simp only [spouseExtra,SeparateSpouse.section151,SeparateSpouse.line12d]
  grind [B.additionalUnit]

theorem unresolved_box (s : SeparateSpouse) (valid : s.consistent)
    (nonzero : 0 < s.units) (conflict : s.section151 ≠ s.line12d) :
    (validateSeparate .mfs (some false) (some s)).toOption = none := by
  simp [validateSeparate,valid,nonzero,conflict,Except.toOption]
  rfl

end TaxLaw.Definitions
