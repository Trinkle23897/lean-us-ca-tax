import TaxLaw.CheckCorporateCaliforniaCharge
import TaxLaw.ChapterPosting

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open EnterpriseLaw (Venue LedgerEntry ErrorOfLaw Correction NewEntry)

def postGaps := "Original posting date and statutory subdivisions"
def correct (k : Correction) (x : ErrorOfLaw) := finding postGaps (EnterpriseLaw.repost k x)

def LawPosting (k : Correction) (x : ErrorOfLaw) := Finding postGaps (NewEntry k x)

theorem relates_back (k : Correction) (x : ErrorOfLaw) (y : Outcome LedgerEntry) :
    correct k x = y ↔ LawPosting k x y :=
  found (EnterpriseLaw.same_days_and_amounts k x) y

def samplePosting (k : Correction) : ErrorOfLaw :=
  let (a,b) : Venue × Venue := match k with
    | .ordinary => (.ordinary23151_1 "d",.ordinary23151_1 "c")
    | .finance => (.bank23181 "a",.bank23181 "f")
    | .wrongChapter => (.chThree,.otherChTwo "23151")
  ⟨⟨a,.assessment,⟨2025,7,1⟩,94000,1200,500⟩,b⟩

def postingRule (k : Correction) := rule (LawPosting k) (correct k) (relates_back k) (samplePosting k)

/-- Imposed amounts and common periods come from the applicable charging
    sections. Each Chapter 2 entry identifies a separate liability. -/
structure Imposed where
  number : Nat
  taxpayer : Nat
  period : Dates
  taxMillionthsOfDollar : Nat
  deriving Repr, ToJson, FromJson

structure OffsetClaim where
  chapter3 : Imposed
  chapter2 : List Imposed
  deriving Repr, ToJson, FromJson

def compatible (a b : Imposed) := a.period == b.period && a.taxpayer == b.taxpayer

def totalCredit (a : Imposed) (xs : List Imposed) :=
  ((xs.filter (compatible a)).map Imposed.taxMillionthsOfDollar).sum

def SameTaxpayerAndPeriod (a : Imposed) : List Imposed → Nat → Prop
  | [], n => n = 0
  | b::bs, n => ∃ m, SameTaxpayerAndPeriod a bs m ∧
      ((a.taxpayer = b.taxpayer ∧ a.period = b.period ∧ n = m+b.taxMillionthsOfDollar) ∨
       ((a.taxpayer ≠ b.taxpayer ∨ a.period ≠ b.period) ∧ n = m))

theorem imposed_in_period (a : Imposed) (xs : List Imposed) (n : Nat) :
    totalCredit a xs = n ↔ SameTaxpayerAndPeriod a xs n := by
  induction xs generalizing n with
  | nil => simp [totalCredit,SameTaxpayerAndPeriod,eq_comm]
  | cons b bs ih =>
    simp only [SameTaxpayerAndPeriod,←ih]
    cases pair : compatible a b <;> simp [totalCredit,pair] <;> simp [compatible] at pair <;> grind

def accountReady (x : OffsetClaim) :=
  x.chapter3.period.ordered && x.chapter2.all (·.period.ordered) &&
    decide (x.chapter2.map Imposed.number).Nodup

inductive OffsetFacts where
  | calculation (items : OffsetClaim)
  | posting (error : ErrorOfLaw)
  deriving Repr, ToJson, FromJson

inductive OffsetEffect where
  | afterOffset (offsetMillionths : Nat) (remainingMillionths : Nat)
  | booked (entry : LedgerEntry)
  deriving Repr, ToJson, DecidableEq

def remainingIncomeTax (x : OffsetClaim) : OffsetEffect :=
  let due := x.chapter3.taxMillionthsOfDollar
  let other := totalCredit x.chapter3 x.chapter2
  .afterOffset (min other due) (due - other)

def Balance23503 (x : OffsetClaim) : OffsetEffect → Prop
  | .booked _ => False
  | .afterOffset used left => ∃ n, SameTaxpayerAndPeriod x.chapter3 x.chapter2 n ∧
      left + used = x.chapter3.taxMillionthsOfDollar ∧ used ≤ n ∧ (used = n ∨ left = 0)

theorem saturates_at_liability (x : OffsetClaim) (v : OffsetEffect) :
    remainingIncomeTax x = v ↔ Balance23503 x v := by
  cases v <;> simp [remainingIncomeTax,Balance23503,←imposed_in_period]
  omega

def ChargedToTwo (q : ErrorOfLaw) : OffsetEffect → Prop
  | .booked b => NewEntry .wrongChapter q b
  | _ => False

def accountGap := "Distinct tax liabilities and corresponding taxable periods"
def runOffset : OffsetFacts → Outcome OffsetEffect
  | .calculation x => requireFacts (accountReady x) accountGap (assess true false (remainingIncomeTax x))
  | .posting q => finding postGaps ((EnterpriseLaw.repost .wrongChapter q).map OffsetEffect.booked)

def LawOffset : OffsetFacts → Outcome OffsetEffect → Prop
  | .calculation x, y => Supported (accountReady x) accountGap (Determination True False (Balance23503 x) y) y
  | .posting q, y => Finding postGaps (ChargedToTwo q) y

theorem offset_and_reposting (x : OffsetFacts) (v : Outcome OffsetEffect) :
    runOffset x = v ↔ LawOffset x v := by
  cases x with
  | calculation c => exact supported Iff.rfl (determines (by simp) (by simp) (saturates_at_liability c) v)
  | posting q =>
    apply found
    intro r
    cases r <;> simp [ChargedToTwo, Option.map_eq_some_iff, ← EnterpriseLaw.same_days_and_amounts]

def registeredOnly : CaliforniaYear :=
  let m := fromOutside.minimum
  let r := Enrollment.mk false ⟨2012,1,1⟩ none none none
  {fromOutside with minimum := {m with enrollments := [r]}, currentNet := some ⟨0,1200000,[]⟩}

def matchingClaims : OffsetFacts :=
  let y := registeredOnly
  let i := (computeAmounts y.industry y.minimum false ⟨0,1200000,[]⟩).measuredMillionthsOfDollar
  let f := (floorDollars y.minimum)*1000000
  .calculation ⟨⟨11,8,calendar,i⟩,[⟨23,8,calendar,f⟩,⟨35,1,calendar,600000000⟩]⟩

def offsetRule := rule LawOffset runOffset offset_and_reposting matchingClaims

theorem credit_limited_to_same_company :
    runCharge .income registeredOnly = .ordinary ⟨.current,.chapter3,⟨884,1200000,0,1060800000,1060800000⟩⟩ ∧
    runOffset matchingClaims = .ordinary (.afterOffset 800000000 260800000) := by decide +kernel

end TaxLaw.CheckCorporate
