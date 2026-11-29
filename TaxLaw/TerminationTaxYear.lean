import TaxLaw.StartOfSubchapterS
namespace TaxLaw.SubSLaw
open Lean
/-- One §1366(a)(1) item. Income and expense may be signed.
    Days and the cumulative percent of distinct shares sold or
    exchanged have already been determined. The termination date
    belongs to the short C year. -/
structure BrokenYear where
 totalDays : Nat
 daysBefore : Nat
 before : Int
 after : Int
 elect : Bool
 allDuringSAndFirstCDayConsent : Bool
 item338 : Bool
 transferredBP : Nat
 cDueWithExtensions : Nat
 cTaxable : Nat
 annualizedTax : Nat
 deriving Repr,ToJson,FromJson
def closing (x : BrokenYear) :=
 x.item338 || x.transferredBP≥5000 || (x.elect && x.allDuringSAndFirstCDayConsent)
structure ShortItems where
 separate : Bool
 sNumerator : Int
 cNumerator : Int
 denominator : Nat
 sYearCountsForCarry : Bool
 sReturnDue : Nat
 /-- None means use Chapter 13, not the US §1362(e)(5) fractions. -/
 federalAnnualizedIncomeAndTaxRatios : Option ((Nat × Nat) × (Nat × Nat))
 deriving Repr,ToJson,DecidableEq
def annualized (x : BrokenYear) :=
 let c:=x.totalDays-x.daysBefore
 ((x.cTaxable*x.totalDays,c),(x.annualizedTax*c,x.totalDays))
def sPortion (x : BrokenYear) :=
 if closing x then x.before*x.totalDays else (x.before+x.after)*x.daysBefore
def shortPeriods (ca : Bool) (x : BrokenYear) : Option ShortItems :=
 if x.daysBefore>0 && x.daysBefore<x.totalDays && x.transferredBP≤10000 then
   some ⟨closing x,sPortion x,(x.before+x.after)*x.totalDays-sPortion x,x.totalDays,
       false,x.cDueWithExtensions,if ca then none else some (annualized x)⟩
 else none
def TaxPeriods (ca : Bool) (x : BrokenYear) (v : ShortItems) :=
 0<x.daysBefore ∧ x.daysBefore<x.totalDays ∧ x.transferredBP≤10000 ∧
 (v.separate=true ↔ x.item338 ∨ 5000≤x.transferredBP ∨
   (x.elect ∧ x.allDuringSAndFirstCDayConsent)) ∧ v.denominator=x.totalDays ∧
 (v.sNumerator+v.cNumerator)=(x.before+x.after)*x.totalDays ∧
 (if v.separate then v.sNumerator=x.before*x.totalDays
  else v.sNumerator=(x.before+x.after)*x.daysBefore) ∧
 ¬v.sYearCountsForCarry ∧ v.sReturnDue=x.cDueWithExtensions ∧
 v.federalAnnualizedIncomeAndTaxRatios=(if ca then none else some (annualized x))
theorem short_years (ca : Bool) (x : BrokenYear) (v : ShortItems) :
 shortPeriods ca x=some v ↔ TaxPeriods ca x v := by
 rcases v with ⟨sep,a,b,d,m,n,o⟩
 cases sep <;>cases c:closing x <;>simp [shortPeriods,sPortion,TaxPeriods,c] <;>
  simp [closing] at c <;>grind
def divided (n : Nat) : BrokenYear :=
 ⟨365,122,-4400,26000,true,false,false,n,20260415,48600,15330⟩
end TaxLaw.SubSLaw
