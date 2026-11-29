import TaxLaw.MortgageMargin
namespace TaxLaw.FinancingLaw
open Lean
structure Veteran where
 servedActive : Bool
 lastDayService : Date
 applied : Date
 deriving Repr,ToJson,FromJson
def cutoff25 (v : Veteran) := ISO.afterMonths v.lastDayService 300
def timelyVeteran (x : Veteran) : Option Bool :=
 if x.lastDayService.valid && x.applied.valid && (cutoff25 x).valid then
 some (x.servedActive && x.applied.stamp<(cutoff25 x).stamp) else none
theorem strictly_before (x : Veteran) (v : Bool) :
 timelyVeteran x=some v ↔ x.lastDayService.valid ∧ x.applied.valid ∧ (cutoff25 x).valid ∧
 (v ↔ x.servedActive ∧ x.applied.stamp<(cutoff25 x).stamp) := by
 simp [timelyVeteran,ExclusionLaw.sameAnswer v];grind

structure VeteranCapacity where
 year : Nat
 alaskaOregonOrWisconsin : Bool
 issued1979 : Nat
 issued1980Through1984TruncatedJune22 : List Nat
 deriving Repr,ToJson,FromJson
def historyTotal (x : VeteranCapacity) :=
 let a:=x.issued1979
 let ws:=x.issued1980Through1984TruncatedJune22
 a+ws.sum-ws.foldl min a
def yearsIssued (x : VeteranCapacity) := (x.issued1980Through1984TruncatedJune22.filter (· > 0)).length
def veteranLimit (x : VeteranCapacity) : Option Fraction :=
 if x.year<2006 then none
 else if x.alaskaOregonOrWisconsin then some (min 5 (x.year-2005)*20000000,1)
 else if x.issued1980Through1984TruncatedJune22.length=5 ∧ yearsIssued x>0 then
 some (historyTotal x,yearsIssued x) else none
theorem limit_after_phase_in (x : VeteranCapacity) (v : Fraction) :
 veteranLimit x=some v ↔ x.year≥2006 ∧
 (if x.alaskaOregonOrWisconsin then
    (x.year<2010 → v.1=(x.year-2005)*20000000) ∧ (x.year≥2010 → v.1=100000000) ∧ v.2=1
  else x.issued1980Through1984TruncatedJune22.length=5 ∧ yearsIssued x>0 ∧
    v.1=historyTotal x ∧ v.2=yearsIssued x) := by
 cases a:x.alaskaOregonOrWisconsin <;> cases v <;>simp [veteranLimit,a] <;>grind
structure Rollover where
 principal : Nat
 advanceRefunding : Bool
 balanceRefunded : Nat
 maturity : Nat
 refundedMaturity : Nat
 thirtyTwoYearsAfterOriginal : Nat
 redeemedOregonPropertyTax407_435AtTermOfOneYearOrLess : Bool
 deriving Repr,ToJson,FromJson
def amountVeteran (x : Rollover) : Fraction :=
 (if x.advanceRefunding || x.maturity>max x.refundedMaturity x.thirtyTwoYearsAfterOriginal
  then x.principal else x.principal-x.balanceRefunded,
  if x.redeemedOregonPropertyTax407_435AtTermOfOneYearOrLess then 15 else 1)
theorem last_permitted_maturity (x : Rollover) (v : Fraction) :
 some (amountVeteran x)=some v ↔
 (if !x.advanceRefunding && (x.maturity≤x.refundedMaturity || x.maturity≤x.thirtyTwoYearsAfterOriginal)
 then v.1+min x.principal x.balanceRefunded=x.principal else v.1=x.principal) ∧
 v.2=if x.redeemedOregonPropertyTax407_435AtTermOfOneYearOrLess then 15 else 1 := by
 cases v; simp [amountVeteran];grind
structure StateVeteran where
 limitFacts : VeteranCapacity
 obligationsThisYearIncludingCurrentIssueInFifteenths : Nat
 stateGeneralObligationAndPriorQualifiedVeteranIssueBefore19840622 : Bool
 allMortgagorsQualifiedVeterans : Bool
 deriving Repr,ToJson,FromJson
def stateCheck (x : StateVeteran) := (veteranLimit x.limitFacts).map fun v=>
 x.stateGeneralObligationAndPriorQualifiedVeteranIssueBefore19840622 && x.allMortgagorsQualifiedVeterans &&
 x.obligationsThisYearIncludingCurrentIssueInFifteenths*v.2≤v.1*15
theorem annual_issue_ceiling (x : StateVeteran) (v : Bool) :
 stateCheck x=some v ↔ ∃ a, veteranLimit x.limitFacts=some a ∧
 (v ↔ x.stateGeneralObligationAndPriorQualifiedVeteranIssueBefore19840622 ∧
 x.allMortgagorsQualifiedVeterans ∧ x.obligationsThisYearIncludingCurrentIssueInFifteenths*a.2≤15*a.1) := by
 cases h:veteranLimit x.limitFacts <;> simp [stateCheck,h,ExclusionLaw.sameAnswer v];grind
end TaxLaw.FinancingLaw
