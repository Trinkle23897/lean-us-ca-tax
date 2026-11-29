import TaxLaw.StateDividendAfterFinding
import TaxLaw.StockYear
namespace TaxLaw.SubSLaw
open Lean
open SmallFirm
deriving instance Repr, ToJson, FromJson for Determination
deriving instance Repr, ToJson, FromJson for AfterS
/-- Days are civil indices, not yyyymmdd values. 'audit' means a
    post-termination audit adjusting an S-period income, deduction
    or loss. In its absence, only a prior-termination finding starts
    a special window. Verify anniversary and statutory due date. -/
structure Window where
 dates : AfterS
 audit : Bool
 periodsInCivilDaysVerified : Bool
 deriving Repr,ToJson,FromJson
def events (x : Window) :=
 if x.audit || x.dates.wasTerminatedEarlier then x.dates
 else {x.dates with determination:=.none}
def windows (ca : Bool) (x : Window) :=
 if x.periodsInCivilDaysVerified then some (transition ca (events x)) else none
def withinOne (x : AfterS) :=
 x.lastDayOfS<x.date ∧ (x.date≤x.anniversary ∨ x.date≤x.dueWithExtension)
def within120 (ca : Bool) (x : AfterS) :=
 (x.determination=.federal1313orIRSAgreement ∨ (ca ∧ x.determination≠.none)) ∧
 x.lastDayOfS<x.date ∧ x.determinationDate≤x.date ∧ x.date-x.determinationDate<120
def PriorYear (ca : Bool) (x : Window) (z : Bool × Nat × Nat × Nat) :=
 let q:=events x
 let a:=z.2.1+z.2.2.1
 let full:=(withinOne q ∧ ¬q.optOutWithConsents) ∨ (within120 ca q ∧ q.wasTerminatedEarlier)
 x.periodsInCivilDaysVerified ∧
 (z.1=true ↔ withinOne q ∨ (within120 ca q ∧ q.wasTerminatedEarlier)) ∧
 a+z.2.2.2=q.money ∧ z.2.1=min a q.stockBasis ∧
 (full → a=min q.money q.aaaAvailable) ∧
 (¬full ∧ within120 ca q → a=min q.money (min q.aaaAvailable q.auditIncreasesRemaining)) ∧
 (¬full ∧ ¬within120 ca q → a=0)
theorem two_clocks (ca : Bool) (x : Window) (z : Bool × Nat × Nat × Nat) :
 windows ca x=some z ↔ PriorYear ca x z := by
 have a (q : AfterS) : withinOne q ↔ ordinaryWindow q=true := by simp [withinOne,ordinaryWindow];omega
 have b (q : AfterS) : within120 ca q ↔ specialWindow ca q=true := by
   simp [within120,specialWindow,established];grind
 rcases z with ⟨p,u,v,r⟩
 cases h:x.periodsInCivilDaysVerified <;>simp [windows,PriorYear,h,a,b]
 generalize events x=q
 simp only [transition]
 cases ordinaryWindow q <;>cases specialWindow ca q <;>cases q.wasTerminatedEarlier <;>
   cases q.optOutWithConsents <;>cases p <;>simp <;>omega
def finding (extra : Nat) (earlier := false) : Window :=
 ⟨⟨1000,1365,1258,false,1600+extra,.finalFTBDisposition,1600,earlier,8000,15000,22000,6000⟩,true,true⟩
end TaxLaw.SubSLaw
