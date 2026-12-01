import TaxLaw.CheckCorporateCirculationCosts

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Writeoff

inductive Expense where
  | publication (record : Publisher.Expenses)
  | research174 (amount : Nat)
  | developmentFormer24423 (taxYearBegan : Nat) (amount : Nat)
  | development616a (amount : Nat)
  | exploration617a (amount : Nat)
  | other
  deriving Repr, ToJson, FromJson

inductive Source where
  | state24364 | federal174aAsOf2015 | state24423 | federal616a | federal617a | neither
  deriving Repr, DecidableEq, ToJson

inductive Spread where
  | years (number : Nat) | months (number : Nat) | noElection
  deriving Repr, DecidableEq, ToJson

structure Terms where
  foreignMinimumCredit : Bool := false
  income936Rule : Bool := false
  source : Source
  availableBefore291Cents : Nat
  uponElection : Spread
  deriving Repr, ToJson, DecidableEq

def sourceTerms (s : Source) (a : Nat) : Terms :=
  { source := s, availableBefore291Cents := a
    uponElection :=
      if a == 0 then .noElection else if s == .state24364 then .years 3
      else if s == .state24423 then .months 60 else .years 10 }

def read59 : Expense → Option Terms
  | .publication record =>
      (Publisher.accounting record).map (fun v => sourceTerms .state24364 v.deductibleUnder24364Cents)
  | .research174 a => some (sourceTerms .federal174aAsOf2015 a)
  | .developmentFormer24423 year a => some (sourceTerms .state24423 (if year < 2024 then a else 0))
  | .development616a a => some (sourceTerms .federal616a a)
  | .exploration617a a => some (sourceTerms .federal617a a)
  | .other => some (sourceTerms .neither 0)

def Qualified : Expense → Source → Nat → Prop
  | .publication p, s, a => s = .state24364 ∧
      ∃ t, Publisher.accounting p = some t ∧ t.deductibleUnder24364Cents = a
  | .research174 n, s, a => s = .federal174aAsOf2015 ∧ a = n
  | .developmentFormer24423 y n, s, a => s = .state24423 ∧ (y ≤ 2023 → a = n) ∧ (2024 ≤ y → a = 0)
  | .development616a n, s, a => s = .federal616a ∧ a = n
  | .exploration617a n, s, a => s = .federal617a ∧ a = n
  | .other, s, a => s = .neither ∧ a = 0

def Period (v : Terms) :=
  (v.availableBefore291Cents = 0 ∧ v.uponElection = .noElection) ∨
    (v.availableBefore291Cents > 0 ∧
      ((v.source = .state24423 ∧ v.uponElection = .months 60) ∨
       (v.source = .state24364 ∧ v.uponElection = .years 3) ∨
       (v.source ∉ [Source.state24423, .state24364] ∧ v.uponElection = .years 10)))

theorem substituted_deductions (q : Expense) (v : Terms) : read59 q = some v ↔
    ¬v.foreignMinimumCredit ∧ ¬v.income936Rule ∧ Qualified q v.source v.availableBefore291Cents ∧ Period v := by
  cases q <;> cases v <;>
    simp [read59, sourceTerms, Qualified, Period, Option.map_eq_some_iff] <;> grind

def company59 := established "核实报刊发行支出及应计入资本的金额" substituted_deductions
  (.publication Publisher.publisher)

structure DevelopmentCosts where
  yearBegan : Nat
  otherwiseAllowedUnderFormer24423Cents : Nat
  crudeProducer : Bool
  exclusion613Ad2 : Bool
  exclusion613Ad4 : Bool
  nonproductiveConclusivelyEstablished : Bool
  deriving Repr, ToJson, FromJson

structure Section291 where
  federalDefault : String
  stateSubstitution : String
  remainingUnderFormer24423TenthsOfCent : Nat
  spreadOver60MonthsTenthsOfCent : Nat
  deriving Repr, ToJson, DecidableEq

def corporatePreference (x : DevelopmentCosts) : Section291 :=
  let amount := if x.yearBegan < 2024 then x.otherwiseAllowedUnderFormer24423Cents else 0
  let deferred := if x.crudeProducer && (x.exclusion613Ad2 || x.exclusion613Ad4) &&
    !x.nonproductiveConclusivelyEstablished then 3 * amount else 0
  ⟨"IRC §291 subject to California exceptions","§291(b)(1)(A) → former RTC §24423",10 * amount - deferred,deferred⟩

theorem repeal_and_recovery (x : DevelopmentCosts) (v : Section291) :
    some (corporatePreference x) = some v ↔ v.federalDefault = "IRC §291 subject to California exceptions" ∧
      v.stateSubstitution = "§291(b)(1)(A) → former RTC §24423" ∧
      (2024 ≤ x.yearBegan → v.remainingUnderFormer24423TenthsOfCent + v.spreadOver60MonthsTenthsOfCent = 0) ∧
      (x.yearBegan ≤ 2023 →
        v.remainingUnderFormer24423TenthsOfCent + v.spreadOver60MonthsTenthsOfCent =
          10 * x.otherwiseAllowedUnderFormer24423Cents ∧
        v.spreadOver60MonthsTenthsOfCent =
          if x.crudeProducer ∧ (x.exclusion613Ad2 ∨ x.exclusion613Ad4) ∧ ¬x.nonproductiveConclusivelyEstablished
          then 3 * x.otherwiseAllowedUnderFormer24423Cents else 0) := by
  cases v
  simp [corporatePreference]
  grind

def company291 := established "" repeal_and_recovery ⟨2025,100000,true,false,true,false⟩

theorem cross_reference_does_not_restore_expensing :
    (read59 (.developmentFormer24423 2023 600)).map (·.uponElection) = some (.months 60) ∧
    (read59 (.developmentFormer24423 2025 600)).map (·.uponElection) = some .noElection ∧
    (corporatePreference ⟨2023,100,true,true,false,false⟩).spreadOver60MonthsTenthsOfCent = 300 ∧
    (corporatePreference ⟨2025,100,true,true,false,false⟩).spreadOver60MonthsTenthsOfCent = 0 := by decide +kernel

/-- IRS Publication 5652, chapter 4 §E(3)–(4). Use the evidence at original or amended filing. -/
theorem nonproductive_well_not_deferred (x : DevelopmentCosts)
    (proof : x.nonproductiveConclusivelyEstablished) :
    (corporatePreference x).spreadOver60MonthsTenthsOfCent = 0 := by
  simp [corporatePreference,proof]

end Writeoff
end TaxLaw.CheckCorporate
