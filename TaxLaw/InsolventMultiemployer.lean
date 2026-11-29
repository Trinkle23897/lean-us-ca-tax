import TaxLaw.MultiemployerOutlook
namespace TaxLaw.RetirementLaw
open Lean
/-- §418E(a),(b),(c),(e),(f),(h). Three levels converted to
    the same units. The PBGC alternative and §432(e)(9)
    override are limited to the specified suspension rules. -/
inductive Assistance where
 | mayApply | mustApply | neither
 deriving Repr, DecidableEq, ToJson

structure Insolvency where
 multiemployer : Bool
 insufficientWhenDue : Bool
 insolventUnderD : Bool
 alternativeProcedurePrescribed : Bool
 operatingUnder432e9 : Bool
 totalUnderPlan : Nat
 basic : Nat
 resourceLevel : Nat
 expectsAMonthBelowBasic : Bool
 deriving Repr, ToJson, FromJson

structure Relief418 where
 defaultSuspension : Option Nat
 notifyIfNoGreaterThanBasic : Bool
 assistance : Assistance
 deriving Repr, DecidableEq, ToJson

def insolvent (p : Insolvency) := p.multiemployer && (p.insufficientWhenDue || p.insolventUnderD)

def aid (x : Insolvency) : Assistance :=
 if x.resourceLevel < x.basic then .mustApply
 else if x.resourceLevel > x.basic && x.expectsAMonthBelowBasic then .mayApply
 else .neither

def payments418 (p : Insolvency) : Option (Option Relief418) :=
 if !insolvent p then some none
 else if p.basic > p.totalUnderPlan then none
 else
  let suspend := if p.alternativeProcedurePrescribed || p.operatingUnder432e9 then none
                 else some (EmployeePlan.suspend p.totalUnderPlan p.basic p.resourceLevel)
  some (some ⟨suspend,decide (p.resourceLevel ≤ p.basic),aid p⟩)

def SuspensionAmount (p : Insolvency) (v : Option Nat) :=
 match v with
 | none => p.alternativeProcedurePrescribed ∨ p.operatingUnder432e9
 | some n => ¬p.alternativeProcedurePrescribed ∧ ¬p.operatingUnder432e9 ∧
     n+min p.totalUnderPlan (max p.basic p.resourceLevel)=p.totalUnderPlan ∧
     p.basic+n≤p.totalUnderPlan

def AidOptions (q : Insolvency) (v : Assistance) :=
  (v=.mustApply ↔ q.resourceLevel<q.basic) ∧
  (v=.mayApply ↔ q.resourceLevel>q.basic ∧ q.expectsAMonthBelowBasic)

theorem distinct_notification_and_assistance (p : Insolvency) (v : Option Relief418) :
    payments418 p = some v ↔
      (¬insolvent p ∧ v=none) ∨
      (insolvent p ∧ p.basic ≤ p.totalUnderPlan ∧ ∃ y, v=some y ∧
        SuspensionAmount p y.defaultSuspension ∧
        (y.notifyIfNoGreaterThanBasic ↔ p.resourceLevel ≤ p.basic) ∧ AidOptions p y.assistance) := by
  have opt (a : Assistance) : aid p = a ↔ AidOptions p a := by
    cases a <;> simp [aid,AidOptions] <;> grind
  have usual (v : Option Nat) (ok : p.basic ≤ p.totalUnderPlan) :
      (if p.alternativeProcedurePrescribed || p.operatingUnder432e9 then none else
        some (EmployeePlan.suspend p.totalUnderPlan p.basic p.resourceLevel)) = v ↔ SuspensionAmount p v := by
    cases v <;> simp [SuspensionAmount,EmployeePlan.suspend] <;> grind
  by_cases b:p.basic≤p.totalUnderPlan
  · cases v with
    | none => simp [payments418,b,Nat.not_lt.mpr b]
    | some r =>
      cases r
      simp [payments418,b,Nat.not_lt.mpr b,←opt,←usual _ b];grind
  · simp [payments418,b];grind

structure Comparison where
 criticalNow : Bool
 firstCriticalYear : Bool
 yearsSinceComparison : Nat
 adverseFiveYearProjectionNotReversed : Bool
 assets : Nat
 benefits : Nat
 deriving Repr, ToJson, FromJson

def forecastDue (q : Comparison) :=
 let test := q.criticalNow && (q.firstCriticalYear ||
   q.yearsSinceComparison ≥ (if q.adverseFiveYearProjectionNotReversed then 1 else 3))
 (test,test && q.assets ≤ 3*q.benefits)

theorem compare_then_test (q : Comparison) (v : Bool × Bool) :
    some (forecastDue q)=some v ↔
     (v.1 ↔ q.criticalNow ∧ (q.firstCriticalYear ∨ q.yearsSinceComparison≥3 ∨
           (q.yearsSinceComparison>0 ∧ q.adverseFiveYearProjectionNotReversed))) ∧
     (v.2 ↔ v.1 ∧ ¬(q.assets>3*q.benefits)) := by
  cases v; simp [forecastDue];grind

def troubleAt (amount : Nat) : Insolvency := ⟨true,true,false,false,false,340000,200000,amount,true⟩
end TaxLaw.RetirementLaw
