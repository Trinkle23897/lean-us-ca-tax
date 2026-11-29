import TaxLaw.WeeklyYear
namespace TaxLaw.AccountingYear
open Lean
open SourceReading
open California (Date)
open SmallFirm (Years Weighted weighted spans effective)

-- This concerns references, separate from the rate a charging provision
-- itself imposes. Both highest rates use the same unit (parts per million).
inductive Top where | none | individual | corporation
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Commencement where
  | beginningAfter | endingAfter | beginningOnOrAfter | effectiveDay
  deriving FromJson, ToJson, Repr, DecidableEq

inductive Excluded where
  | no | section1f | section1i | otherOverride
  deriving FromJson, ToJson, Repr, DecidableEq

structure RateChange where
  actualPeriod : Interval
  namedDate : Date
  kind : Commencement
  exclusion : Excluded
  repealed : Bool
  oldFull : Nat
  newFull : Nat
  highest : Top
  oldTopPPM : Nat
  newTopPPM : Nat
  chapterReference : Bool
  referenceImposesTax : Bool
  deriving FromJson, ToJson, Repr

def transition (s : RateChange) : Years :=
  ⟨s.actualPeriod.first,s.actualPeriod.last,s.namedDate,
   s.kind == .beginningAfter || s.kind == .endingAfter,
   s.repealed,true,s.exclusion != .no,s.oldFull,s.newFull,0,false⟩

def blended (s : RateChange) := s.highest != .none &&
  s.oldTopPPM != (if s.repealed then 0 else s.newTopPPM) &&
  s.chapterReference && !s.referenceImposesTax

structure QuotientRate where
  numeratorPPM : Nat
  denominator : Nat
  deriving ToJson, DecidableEq, Repr

structure Computation where
  changeDay : Date
  liability : Weighted
  highestReference : Option QuotientRate
  deriving ToJson, DecidableEq, Repr

def tax (s : RateChange) : Computation :=
  let x := transition s
  let v := weighted false x
  let n := v.beforeDays*s.oldTopPPM + v.onOrAfterDays*(if s.repealed then 0 else s.newTopPPM)
  ⟨effective x,v,if blended s then some ⟨n,v.beforeDays+v.onOrAfterDays⟩ else none⟩

def mixed (s : RateChange) := spans false (transition s)

def change (s : RateChange) : Option Computation := if mixed s then some (tax s) else none

theorem taxable_split (s : RateChange) (v : Computation) :
    change s = some v ↔ s.exclusion = .no ∧
      s.actualPeriod.first.valid ∧ s.actualPeriod.last.valid ∧ s.namedDate.valid ∧
      s.actualPeriod.first.stamp < (effective (transition s)).stamp ∧
      (effective (transition s)).stamp ≤ s.actualPeriod.last.stamp ∧ tax s = v := by
  simp [change,mixed,spans,transition,and_assoc]
  grind

theorem first_day_not_split (s : RateChange) (h : effective (transition s) = s.actualPeriod.first) :
    change s = none := by
  cases e : change s with
  | none => rfl
  | some v =>
    have k := (taxable_split s v).mp e
    rw [h] at k
    omega

theorem next_day (s : RateChange) :
    effective (transition s) =
      if s.kind = .beginningAfter ∨ s.kind = .endingAfter
      then California.Statute.tomorrow s.namedDate else s.namedDate := by
  simp [effective,transition,California.Statute.plusDays]

theorem repeal_zero (s : RateChange) (h : s.repealed) :
    (tax s).liability.numerator = (tax s).liability.beforeDays * s.oldFull := by
  simp [tax,weighted,transition,h]

theorem top_reference (s : RateChange) (h : change s = some v) :
    v.highestReference.isSome ↔
      s.highest ≠ .none ∧ s.oldTopPPM ≠ (if s.repealed then 0 else s.newTopPPM) ∧
      s.chapterReference ∧ ¬s.referenceImposesTax := by
  have := ((taxable_split _ _).mp h).2.2.2.2.2.2
  subst v
  simp [tax,blended,and_assoc]

theorem state_balance (s : Years) :
    let q := weighted true s
    (s.noticeAndDemand = true → q.weightedTax + q.stateRefundOrCredit = s.paidUnderOld + q.stateDueOnDemand) ∧
    (s.noticeAndDemand = false → q.stateDueOnDemand = 0) := by
  simp [weighted]; split <;> grind

/-- Bind repeal to a zero post-change amount. Top-rate references keep
    their exact day quotient even if tax is displayed in rounded units. -/
def statute15 : Article "US:15" := ⟨checked mixed RateChange.repealed
  (fun x => tax {x with repealed := false}) (fun x => tax {x with repealed := true}) tax
  (by
    intro x _
    cases e : x.repealed <;> simp only [Bool.false_eq_true,↓reduceIte]
    all_goals rw [← e])⟩

def transitionExample (repeal : Bool) (charge := false) : RateChange :=
  ⟨⟨⟨2017,7,1⟩,⟨2018,6,30⟩⟩,⟨2017,12,31⟩,.beginningAfter,.no,
   repeal,if repeal then 400000 else 340000,210000,if repeal then .none else .corporation,
   350000,210000,true,charge⟩

-- A hypothetical change across a 52-week year checks which days bear
-- each charge. The two rates do not represent actual 2025 amendments.
def weeklyExample (exc : Excluded) : RateChange :=
  { transitionExample false with
    actualPeriod := actual (decemberWeek .rate15).election
    namedDate := ⟨2025,1,1⟩
    kind := .beginningOnOrAfter
    exclusion := exc }

theorem first_three_days :
    (change (weeklyExample .no)).map (·.liability.beforeDays) = some 3 ∧
    (change (weeklyExample .section1f)) = none ∧
    (change (weeklyExample .section1i)) = none := by decide +kernel
end TaxLaw.AccountingYear
