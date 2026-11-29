import TaxLaw.PlanInformation
import California.Administration
namespace TaxLaw.Mandated
open SourceReading Procedure Merchants Lean
structure Month where
  atLeastOneDayEssential : Bool
  exceptedAndGapBreak : Bool
  requiredAnnualPremiumNetAssistance : Option Nat
  deriving Repr,ToJson,FromJson
def unaffordable (incomeAfterSalaryReductionAddback contribution : Nat) :=
  decide (10000*contribution > 728*incomeAfterSalaryReductionAddback)
def failure (income : Nat) (m : Month) :=
  !m.atLeastOneDayEssential && !m.exceptedAndGapBreak &&
    !m.requiredAnnualPremiumNetAssistance.any (unaffordable income)
theorem one_day (m : Month) (i : Nat) (h : m.atLeastOneDayEssential) : failure i m = false := by
  simp [failure,h]
theorem exact_cost (i p : Nat) (eq : 10000*p = 728*i) :
    failure i ⟨false,false,some p⟩ = true := by simp [failure,unaffordable,eq]
structure Span where
  fromZero : Nat
  untilZero : Nat
  carried : Nat
  deriving Repr,DecidableEq,ToJson
def Span.duration (s : Span) := s.untilZero-s.fromZero+s.carried
def Span.at (s : Span) (j : Nat) := decide (s.fromZero ≤ j ∧ j < s.untilZero)
def firstGap (previous : Nat) (gaps : List Bool) :=
  let candidates := (List.range gaps.length).filterMap fun j =>
    if j>0 && gaps[j-1]? == some true then none else
    let count := ((gaps.drop j).takeWhile id).length
    let s : Span := ⟨j,j+count,if j==0 then previous else 0⟩
    if count>0 && California.Admin.shortGap true s.duration then some s else none
  candidates.head?
def penalized (gaps : List Bool) (excluded : Option Span) (j : Nat) :=
  gaps[j]? == some true && !excluded.any (·.at j)
def uncovered (previous : Nat) (gaps : List Bool) :=
  (List.range gaps.length).map (penalized gaps (firstGap previous gaps))
theorem only_when_missing (ms : List Bool) (gap : Option Span) (n : Nat)
    (h : penalized ms gap n) : ms[n]? = some true ∧ gap.any (·.at n) = false := by
  simpa [penalized] using h
theorem carries_across :
    uncovered 1 [true,true,false,true] = [false,false,false,true] ∧
    uncovered 1 [true,true,true,false] = [true,true,true,false] ∧
    uncovered 0 [true,true,true,true,false,true] = [true,true,true,true,false,false] := by decide +kernel
def shortPeriods : Article "CA:61023" :=
  ⟨onFacts (fun q : Nat × List Bool => uncovered q.1 q.2)⟩
def exemptIncome (gross agi : Nat) (limits : Nat × Nat) :=
  gross<limits.1 || agi<limits.2
def means : Article "CA:61020" :=
  ⟨onFacts (fun q : Nat × Nat × (Nat × Nat) × Nat × Nat =>
    let (gross,agi,limits,salary,required) := q
    exemptIncome gross agi limits || unaffordable (agi+salary) required)⟩
end TaxLaw.Mandated
