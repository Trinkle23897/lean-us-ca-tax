import TaxLaw.YearOfExpense
namespace TaxLaw.CarryLaw
open Lean
-- §461(h) with the earlier return rule (§1.461-5, Pub. 538).
-- Work with each identified amount separately. Dates are verified
-- stamps. Partial payments or performance can give different dates.
inductive Performance where
 | service | property | use | providing | compensationOrTort | regulated
 deriving Repr,DecidableEq,ToJson,FromJson
structure Accrual where
 year : Nat
 statutoryReserve : Bool
 allEventsByYearEnd : Bool
 reasonableAccuracy : Bool
 kind : Performance
 receivedOrProvidedOrUsed : Nat
 paymentDate : Nat
 specialRegulatoryDate : Option Nat
 recurringAndConsistent : Bool
 regulationsPermitRecurring : Bool
 shelter : Bool
 considersFinancialStatements : Bool
 immaterialOrBetterMatch : Bool
 timelyFilingDate : Nat
 claimedOnValidAmendment : Bool
 reasonablePeriodEnd : Nat
 deriving Repr,ToJson,FromJson
def performed (x : Accrual) :=
 match x.specialRegulatoryDate with
 | some a=>some a
 | none=>match x.kind with
   | .compensationOrTort=>some x.paymentDate
   | .regulated=>none
   | _=>some x.receivedOrProvidedOrUsed
def normalDeadline (x : Accrual) := min x.reasonablePeriodEnd ((x.year+1)*10000+915)
def recurringBy (x : Accrual) (day : Nat) :=
 x.recurringAndConsistent && x.regulationsPermitRecurring && x.kind != .compensationOrTort &&
 !x.shelter && x.considersFinancialStatements && x.immaterialOrBetterMatch &&
 day≤normalDeadline x && (day≤x.timelyFilingDate || x.claimedOnValidAmendment)
inductive AccrualTest where
 | reserveRule | ordinary | recurring | notYet
 deriving Repr,ToJson,DecidableEq
def incurred (x : Accrual) :=
 if x.statutoryReserve then some AccrualTest.reserveRule
 else if !x.allEventsByYearEnd || !x.reasonableAccuracy then some .notYet
 else (performed x).map fun d=> if d≤x.year*10000+1231 then .ordinary
                             else if recurringBy x d then .recurring else .notYet
def Timely (x : Accrual) (d : Nat) :=
 ¬x.shelter ∧ x.kind≠.compensationOrTort ∧ x.regulationsPermitRecurring ∧
 x.recurringAndConsistent ∧ x.considersFinancialStatements ∧ x.immaterialOrBetterMatch ∧
 d≤x.reasonablePeriodEnd ∧ d≤(x.year+1)*10000+915 ∧ (d≤x.timelyFilingDate ∨ x.claimedOnValidAmendment)
theorem no_tort_exception (x : Accrual) (d : Nat) : recurringBy x d=true ↔ Timely x d := by
 simp [recurringBy,Timely,normalDeadline];grind
def MeetsTiming (x : Accrual) (a : AccrualTest) :=
 (x.statutoryReserve ∧ a=.reserveRule) ∨
 (¬x.statutoryReserve ∧
  (((¬x.allEventsByYearEnd ∨ ¬x.reasonableAccuracy) ∧ a=.notYet) ∨
   (x.allEventsByYearEnd ∧ x.reasonableAccuracy ∧ ∃ d,performed x=some d ∧
     (d≤x.year*10000+1231 → a=.ordinary) ∧ (d>x.year*10000+1231 →
     (Timely x d → a=.recurring) ∧ (¬Timely x d → a=.notYet)))))
theorem before_filing (x : Accrual) (a : AccrualTest) :
 incurred x=some a ↔ MeetsTiming x a := by
 cases h:performed x <;>simp [incurred,MeetsTiming,h,←no_tort_exception] <;>grind
theorem day_of_performance (x : Accrual) (v : Nat) :
 performed x=some v ↔ x.specialRegulatoryDate=some v ∨
 (x.specialRegulatoryDate=none ∧ x.kind≠.regulated ∧
 v=(if x.kind=.compensationOrTort then x.paymentDate else x.receivedOrProvidedOrUsed)) := by
 cases h:x.specialRegulatoryDate <;> cases k:x.kind <;>simp [performed,h,k,eq_comm]
def afterFiling (amend : Bool) : Accrual :=
 ⟨2025,false,true,true,.service,20260915,20261003,none,true,true,false,true,true,20260414,amend,20261001⟩
end TaxLaw.CarryLaw
