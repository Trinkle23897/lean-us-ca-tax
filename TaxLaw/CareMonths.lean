import TaxLaw.AssistancePlan
namespace TaxLaw.JointCondition
open Lean
open PersonalCredit
open TaxCode.Individual (Filing)
structure WorkMonth where
  wagesBeforeAssistance : Nat
  fullTimeAtSchool170 : Bool
  unableQualifyingSpouse21b1C : Bool
  deriving ToJson, FromJson, Repr

structure Period where
  taxpayer : WorkMonth
  spouse : WorkMonth
  chooseTaxpayerIfBothDeemed : Bool
  deriving ToJson, FromJson, Repr

def five (xs : List Period) (member : Period → WorkMonth) :=
  decide (5 ≤ (xs.filter (fun p => (member p).fullTimeAtSchool170)).length)

def mayDeem (student : Bool) (m : WorkMonth) :=
  m.unableQualifyingSpouse21b1C || (m.fullTimeAtSchool170 && student)

def chosen (married student1 student2 : Bool) (m : Period) :=
  let a := mayDeem student1 m.taxpayer
  let b := mayDeem student2 m.spouse
  if !married then Who.neither else if a && (!b || m.chooseTaxpayerIfBothDeemed) then .first
  else if b then .spouse else .neither

def monthly (married student1 student2 : Bool) (n : Nat) (m : Period) :=
  monthlyEarnings n m.taxpayer.wagesBeforeAssistance m.spouse.wagesBeforeAssistance
    (chosen married student1 student2 m)

theorem eligible_school (m : WorkMonth) (xs : List Period) (person : Period → WorkMonth)
    (canWork : !m.unableQualifyingSpouse21b1C) :
    mayDeem (five xs person) m ↔ m.fullTimeAtSchool170 ∧
      (xs.filter (fun p => (person p).fullTimeAtSchool170)).length ≥ 5 := by
  simp [mayDeem,five] at *; grind

theorem one_imputed (m : Period) (married first second : Bool) (n : Nat) :
    let a := m.taxpayer.wagesBeforeAssistance
    let b := m.spouse.wagesBeforeAssistance
    let r := monthly married first second n m
    a ≤ r.1 ∧ b ≤ r.2 ∧ (a = r.1 ∨ b = r.2) ∧
    (a < r.1 → married ∧ mayDeem first m.taxpayer ∧ r.1 = 250*min n 2) ∧
    (b < r.2 → married ∧ mayDeem second m.spouse ∧ r.2 = 250*min n 2) := by
  simp only [monthly,chosen]
  split <;> simp [monthlyEarnings,deemed] <;> grind [monthlyEarnings,deemed]

def amounts (xs : List (Nat × Nat)) := ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)

def earnings (f : Filing) (persons : Nat) (xs : List Period) :=
  let first := five xs Period.taxpayer
  let second := five xs Period.spouse
  amounts (xs.map (monthly (f == .mfj || f == .mfs) first second persons))

def actuallyPaid (xs : List Period) :=
  amounts (xs.map (fun p => (p.taxpayer.wagesBeforeAssistance,p.spouse.wagesBeforeAssistance)))

-- RTC §17052.6(d). Any excluded military amount is distinct
-- from service earnings already subject to California tax.
def earnedHere (earningsSubject activeExcluded : Nat) (retired : Bool) :=
  earningsSubject+(if retired then 0 else activeExcluded)

theorem active_compensation (subject other : Nat) :
    earnedHere subject other false = subject+other ∧
    earnedHere subject other true = subject := ⟨rfl,by simp [earnedHere]⟩

-- Worksheet A in the 2441 instructions and the prior-year
-- worksheet on FTB 3506. Separate 2024 ceilings and expenses.
structure Arrears where
  beforeAndAfterQualifyingVerified : Bool
  count : Nat
  paidThen : Nat
  paidNow : Nat
  deductedOrExcluded : Nat
  lesserEarnings : Nat
  amountUsedLine6 : Nat
  priorFederalAGI : Int
  deriving Repr, ToJson, FromJson

def priorLimit (s : Arrears) :=
  min s.lesserEarnings (limitCare false 2024 s.count s.deductedOrExcluded)

def earlierOkay (s : Arrears) :=
  s.beforeAndAfterQualifyingVerified && s.count > 0 &&
  s.amountUsedLine6 == min s.paidThen (priorLimit s)

def fresh (s : Arrears) := min (priorLimit s) (s.paidThen+s.paidNow)-s.amountUsedLine6

def catchUp (state : Bool) (s : Arrears) :=
  let tentative := California.percent (fresh s) (pctUS 2024 false s.priorFederalAGI)
  if state then (California.percent tentative (pctState 2024 s.priorFederalAGI)).toNat
  else tentative.toNat

theorem prior_paid_once (s : Arrears) (h : earlierOkay s) :
    fresh s ≤ s.paidNow ∧ fresh s+s.amountUsedLine6 = min (priorLimit s) (s.paidThen+s.paidNow) ∧
    (s.amountUsedLine6 = priorLimit s → catchUp true s = 0 ∧ catchUp false s = 0) := by
  simp [earlierOkay] at h
  refine ⟨by unfold fresh; omega,by unfold fresh; omega,?_⟩
  intro paid
  have done : fresh s = 0 := by unfold fresh; omega
  simp [catchUp,done,California.percent,California.nearest]
end TaxLaw.JointCondition
