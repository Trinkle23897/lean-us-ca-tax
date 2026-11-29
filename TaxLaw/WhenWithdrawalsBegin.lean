import TaxLaw.CorrectingMinimumDraws
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)
deriving instance Repr, ToJson, FromJson for Retirement.Arrangement

structure Beginning where
  plan : Retirement.Arrangement
  yearReachingStatutoryAge : Nat
  retirementYear : Option Nat
  ownershipBP : Nat
  ordinaryRuleWithoutEarlierPlanDate : Bool
  deriving Repr, ToJson, FromJson

def appliesAtAge (q : Beginning) :=
  q.plan=.ira ∨ (q.plan=.private401 ∧ q.ownershipBP>500)

def BeginsBy (p : Beginning) (v : Option Date) :=
  p.ordinaryRuleWithoutEarlierPlanDate ∧ p.ownershipBP ≤ 10000 ∧
  ((p.plan=.designatedRoth ∧ v=none) ∨
   (p.plan≠.designatedRoth ∧
      ((appliesAtAge p ∧ v=some ⟨p.yearReachingStatutoryAge+1,4,1⟩) ∨
       (¬appliesAtAge p ∧ p.retirementYear=none ∧ v=none) ∨
       (¬appliesAtAge p ∧ ∃ y, p.retirementYear=some y ∧
          v=some ⟨max y p.yearReachingStatutoryAge+1,4,1⟩))))

def beginningDate (p : Beginning) : Option (Option Date) :=
  if p.ordinaryRuleWithoutEarlierPlanDate && p.ownershipBP ≤ 10000
    then some (Retirement.first p.plan p.ownershipBP p.yearReachingStatutoryAge p.retirementYear) else none

theorem owner_and_retirement (q : Beginning) (v : Option Date) :
    beginningDate q = some v ↔ BeginsBy q v := by
  cases d:q.retirementYear <;> cases r:q.plan <;>
    simp [beginningDate,BeginsBy,Retirement.first,appliesAtAge,d,r] <;> grind

/-- One live traditional IRA owner for calendar 2025. Only when all
    accounts have the same Table III divisor. The least sufficient
    aggregate number of cents is rounded up once. -/
structure ObligatedOwner where
  ageDuring2025 : Nat
  adjusted2024BalancesCents : List Nat
  combinableAndUniformLifetimeTableApplies : Bool
  deriving Repr, ToJson, FromJson

def possibleOwner (q : ObligatedOwner) :=
  q.combinableAndUniformLifetimeTableApplies && !q.adjusted2024BalancesCents.isEmpty &&
     (q.ageDuring2025 < 73 || Retirement.lifeTenths q.ageDuring2025 > 0)

def requiredIRA (q : ObligatedOwner) : Option (Option Date × Nat) :=
  if possibleOwner q then
    some (Retirement.due q.ageDuring2025,Retirement.annualRequired q.ageDuring2025 q.adjusted2024BalancesCents)
  else none

def LeastDue (q : ObligatedOwner) (v : Option Date × Nat) :=
  let age := q.ageDuring2025
  (age < 73 ∧ v=(none,0)) ∨
  (age ≥ 73 ∧ ((age=73 ∧ v.1=some ⟨2026,4,1⟩) ∨ (age>73 ∧ v.1=some ⟨2025,12,31⟩)) ∧
    ∀ n, v.2 ≤ n ↔ q.adjusted2024BalancesCents.sum*10 ≤ n*Retirement.lifeTenths age)

theorem minimal_cent_and_due_date (q : ObligatedOwner) (v : Option Date × Nat) :
    requiredIRA q = some v ↔ possibleOwner q ∧ LeastDue q v := by
  simp only [requiredIRA]
  by_cases h:possibleOwner q
  · by_cases a:q.ageDuring2025<73
    · simp [h,LeastDue,Retirement.due,Retirement.annualRequired,a];grind
    · have pos : 0 < Retirement.lifeTenths q.ageDuring2025 := by
        simp [possibleOwner,a] at h;grind
      have sufficient (n : Nat) := Retirement.adequate_minimum (q.adjusted2024BalancesCents.sum*10)
        (Retirement.lifeTenths q.ageDuring2025) n pos
      have exactAmount (k : Nat) :
          (∀ n, k ≤ n ↔ q.adjusted2024BalancesCents.sum*10 ≤ n*Retirement.lifeTenths q.ageDuring2025)
            ↔ k=Retirement.annualRequired q.ageDuring2025 q.adjusted2024BalancesCents := by
        simp only [←sufficient,Retirement.annualRequired,a,↓reduceIte]
        constructor
        · intro e; exact Nat.le_antisymm ((e _).mpr (Nat.le_refl _)) ((e k).mp (Nat.le_refl k))
        · rintro rfl; simp
      cases v
      simp [h,LeastDue,a,exactAmount,Retirement.due];grind
  · simp [h]

def withdrawAt (age : Nat) : ObligatedOwner :=
  ⟨age,[12600000,12900000],true⟩
end TaxLaw.RetirementLaw
