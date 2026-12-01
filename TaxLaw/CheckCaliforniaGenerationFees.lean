import TaxLaw.CheckCaliforniaHazardousNotice
import TaxLaw.Home

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California


structure Generation where
  wasteYear : Nat
  fee : HazardousFee
  installmentCents : Nat
  firstPaid : Date
  secondPaid : Date
  returnFiled : Date
  installmentsPreviouslyRemittedCents : Nat
  deriving Repr, ToJson, FromJson

structure GenerationDelinquency where
  fiscalYearBeginningJuly : Nat
  timelyFirstThrough : Date
  timelySecondAndReturnThrough : Date
  firstPercent : Nat
  secondPercent : Nat
  returnPercent : Nat
  penaltyHundredthsOfCent : Nat
  interestOnDelinquentPaymentsUnder6591_5 : Bool
  deriving Repr, DecidableEq, ToJson

/-- CDTFA's two-year lag and its next-business-day rule for the three periods. -/
def prepayBy (y : Nat) : Date :=
  if y == 2023 then ⟨2024,12,2⟩ else if y == 2024 then ⟨2025,12,1⟩ else ⟨2026,11,30⟩

def fileBy (y : Nat) : Date :=
  if y == 2023 then ⟨2025,2,28⟩ else if y == 2024 then ⟨2026,3,2⟩ else ⟨2027,3,1⟩

def tier (n : Nat) : Nat :=
  if n == 0 then 0 else if n ≤ 30 then 10 else if n ≤ 60 then 25 else if n ≤ 90 then 50 else 100

def feeBand (n p : Nat) : Prop :=
  (n = 0 ∧ p = 0) ∨ (1 ≤ n ∧ n ≤ 30 ∧ p = 10) ∨ (31 ≤ n ∧ n ≤ 60 ∧ p = 25) ∨
    (61 ≤ n ∧ n ≤ 90 ∧ p = 50) ∨ (91 ≤ n ∧ p = 100)

theorem tier_agrees (n p : Nat) : tier n = p ↔ feeBand n p := by
  unfold tier feeBand
  simp only [beq_iff_eq]
  grind

def afterDays (a b : Date) : Nat := Home.ordinal a - Home.ordinal b

/-- Preserve a review where counting from the nominal versus adjusted deadline changes a tier. -/
def fixedBand (paid nominal adjusted : Date) : Bool :=
  paid.stamp ≤ adjusted.stamp || tier (afterDays paid nominal) == tier (afterDays paid adjusted)

def fixedCounts (x : Generation) :=
  fixedBand x.firstPaid ⟨x.wasteYear+1,11,30⟩ (prepayBy x.wasteYear) &&
  fixedBand x.secondPaid ⟨x.wasteYear+2,2,28⟩ (fileBy x.wasteYear) &&
  fixedBand x.returnFiled ⟨x.wasteYear+2,2,28⟩ (fileBy x.wasteYear)

def generationResult (x : Generation) : GenerationDelinquency :=
  let a := prepayBy x.wasteYear
  let b := fileBy x.wasteYear
  let first := tier (afterDays x.firstPaid a)
  let second := tier (afterDays x.secondPaid b)
  let filing := tier (afterDays x.returnFiled b)
  let total := 2*x.installmentCents
  let raw := (first+second)*x.installmentCents + filing*(total-x.installmentsPreviouslyRemittedCents)
  ⟨x.wasteYear+1,a,b,first,second,filing,min raw (100*total),
    x.installmentCents > 0 && (first > 0 || second > 0)⟩

def percentAndCap (x : Generation) (a : GenerationDelinquency) : Prop :=
  let total := 2*x.installmentCents
  let penalty := a.firstPercent*x.installmentCents + a.secondPercent*x.installmentCents +
    a.returnPercent*(total-x.installmentsPreviouslyRemittedCents)
  a.fiscalYearBeginningJuly = x.wasteYear+1 ∧
  a.timelyFirstThrough = prepayBy x.wasteYear ∧ a.timelySecondAndReturnThrough = fileBy x.wasteYear ∧
  feeBand (afterDays x.firstPaid a.timelyFirstThrough) a.firstPercent ∧
  feeBand (afterDays x.secondPaid a.timelySecondAndReturnThrough) a.secondPercent ∧
  feeBand (afterDays x.returnFiled a.timelySecondAndReturnThrough) a.returnPercent ∧
  a.penaltyHundredthsOfCent = min (100*total) penalty ∧
  (a.interestOnDelinquentPaymentsUnder6591_5 ↔ 0 < x.installmentCents ∧
    (a.firstPercent > 0 ∨ a.secondPercent > 0))

theorem generationResult_agrees (x : Generation) (a : GenerationDelinquency) :
    generationResult x = a ↔ percentAndCap x a := by
  rcases a with ⟨y,p,f,l,m,n,c,i⟩
  unfold generationResult percentAndCap
  simp only [GenerationDelinquency.mk.injEq,←tier_agrees,Nat.add_mul]
  rw [bool_equivalence _ i]
  simp
  grind

def generationReview :=
  "Check the former §25205.5.2 transition, receipt dates, prior installments or weekend tier boundary."

def priorInstallments (x : Generation) : Bool :=
  let received (d : Date) (sameDay : Bool) :=
    if d.stamp < x.returnFiled.stamp || (sameDay && d == x.returnFiled) then x.installmentCents else 0
  let lo := received x.firstPaid false + received x.secondPaid false
  let hi := received x.firstPaid true + received x.secondPaid true
  let a := x.installmentsPreviouslyRemittedCents
  lo ≤ a && a ≤ hi && (a == 0 || a == x.installmentCents || a == 2*x.installmentCents)

def generationRun (x : Generation) : Outcome GenerationDelinquency :=
  recordWhen (x.wasteYear ≥ 2023 && x.wasteYear ≤ 2025 &&
    (x.fee == .hsc25205_5 || (x.fee == .former25205_5_2 && x.wasteYear == 2023)))
    (x.fee == .hsc25205_5 && x.firstPaid.valid && x.secondPaid.valid && x.returnFiled.valid &&
      priorInstallments x && fixedCounts x)
    generationReview (generationResult x)

def generationLaw (x : Generation) : Outcome GenerationDelinquency → Prop :=
  recordLaw ((x.fee = .hsc25205_5 ∧ 2023 ≤ x.wasteYear ∧ x.wasteYear ≤ 2025) ∨
    (x.fee = .former25205_5_2 ∧ x.wasteYear = 2023))
    (fixedCounts x ∧ priorInstallments x ∧
      x.returnFiled.valid ∧ x.firstPaid.valid ∧ x.secondPaid.valid ∧ x.fee = .hsc25205_5)
    generationReview (percentAndCap x)

theorem generation_agrees (x : Generation) (y : Outcome GenerationDelinquency) :
    generationRun x = y ↔ generationLaw x y := by
  apply record_agrees
  · simp; grind
  · simp; grind
  · exact generationResult_agrees x

def waste2025 : Generation :=
  ⟨2025,.hsc25205_5,100000,⟨2026,12,31⟩,⟨2027,3,1⟩,⟨2027,3,1⟩,100000⟩

def handlingPenalty : Rule := rule generationLaw generationRun generation_agrees waste2025

theorem thirty_one_days_and_sunday :
    generationRun waste2025 =
      .ordinary ⟨2026,⟨2026,11,30⟩,⟨2027,3,1⟩,25,0,0,2500000,true⟩ ∧
    generationRun {waste2025 with wasteYear := 2023, fee := .former25205_5_2} =
      .needs generationReview := by decide +kernel

inductive LegacyCharge where
  | disposal25174_1 | generator25205_5 | transportable25205_14 | facility25205_2
  deriving Repr, DecidableEq, ToJson, FromJson

structure LegacyAssessment where
  charge : LegacyCharge
  disposalGenerationOrAuthorization : Date
  due : Date
  deriving Repr, ToJson, FromJson

def preservedRun (x : LegacyAssessment) : Outcome Bool :=
  let event := x.disposalGenerationOrAuthorization
  recordWhen true (event.valid && x.due.valid) "Supply both statutory dates." <|
    match x.charge with
    | .disposal25174_1 => event.stamp ≤ 20220630 && x.due.stamp ≤ 20220930
    | .generator25205_5 => event.stamp ≤ 20211231 && x.due.stamp ≤ 20220228
    | .transportable25205_14 => event.stamp ≤ 20220630 && x.due.stamp ≤ 20221231
    | .facility25205_2 => false

def preservedLaw (x : LegacyAssessment) : Outcome Bool → Prop :=
  let event := x.disposalGenerationOrAuthorization
  recordLaw True (x.due.valid ∧ event.valid) "Supply both statutory dates." fun administerUnderImpositionLaw =>
    administerUnderImpositionLaw ↔
      (x.charge = .generator25205_5 ∧ x.due.stamp ≤ 20220228 ∧ event.stamp ≤ 20211231) ∨
      (event.stamp ≤ 20220630 ∧
        ((x.charge = .transportable25205_14 ∧ x.due.stamp ≤ 20221231) ∨
         (x.charge = .disposal25174_1 ∧ x.due.stamp ≤ 20220930)))

theorem preserved_agrees (x : LegacyAssessment) (y : Outcome Bool) :
    preservedRun x = y ↔ preservedLaw x y := by
  apply record_agrees
  · simp
  · simp [and_comm]
  · intro b
    rw [bool_equivalence _ b]
    cases x.charge <;> simp [and_comm]

def legacyFee : Rule := rule preservedLaw preservedRun preserved_agrees
  ⟨.disposal25174_1,⟨2022,6,30⟩,⟨2022,9,30⟩⟩

theorem disposal_due_september :
    preservedRun ⟨.disposal25174_1,⟨2022,6,30⟩,⟨2022,9,30⟩⟩ = .ordinary true ∧
    preservedRun ⟨.disposal25174_1,⟨2022,6,30⟩,⟨2022,10,1⟩⟩ = .ordinary false := by decide +kernel

end TaxLaw.CheckCalifornia.Amendment
