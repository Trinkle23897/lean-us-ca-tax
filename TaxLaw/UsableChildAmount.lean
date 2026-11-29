import TaxLaw.ExpenseComparison
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual
-- Domestic annual worksheet. Counts after ID, dependency and §24(c)
-- exclusions. taxRoom follows nonrefundable credits applied first.
structure Children where
  status : Filing
  qualifyingCTC : Nat
  qualifyingODC : Nat
  modifiedAGI : Int
  taxRoom : Int
  earned : Int
  socialSecurityTaxes : Nat
  eicAllowed : Nat
  elect911 : Bool
  deriving Repr, ToJson, FromJson
def counts (x : Children) : D.CtcCounts := ⟨x.qualifyingCTC,x.qualifyingODC⟩
def lose (x : Children) := D.ctcReduction x.status x.modifiedAGI
def available (x : Children) := D.ctcAfterPhaseout x.status x.modifiedAGI (counts x)
def used (x : Children) := D.ctcNonrefundable x.status x.modifiedAGI (counts x) x.taxRoom
def actc (x : Children) :=
  D.actcStatute x.status x.modifiedAGI (counts x) x.taxRoom x.earned x.socialSecurityTaxes x.eicAllowed x.elect911
def printedChild (x : Children) := if x.elect911 then 0 else
  D.actcForm x.status x.modifiedAGI (counts x) x.taxRoom x.earned x.socialSecurityTaxes x.eicAllowed
def childAmount (x : Children) :=
  if actc x == printedChild x then some (used x,actc x) else none
def limitedEarned (x : Children) :=
  max ((15*max 0 (x.earned-2500)+50)/100)
    (if x.qualifyingCTC ≥ 3 then max 0 ((x.socialSecurityTaxes:Int)-x.eicAllowed) else 0)
theorem decrease_every_thousand (x : Children) (v : Int) :
    some (lose x) = some v ↔
       let limit := if x.status = .mfj then 400000 else 200000
       (x.modifiedAGI ≤ limit ∧ v = 0) ∨
       (v > 0 ∧ v % 50 = 0 ∧ limit+20*v-1000 < x.modifiedAGI ∧ x.modifiedAGI ≤ limit+20*v) := by
  have f : D.ctcThreshold x.status = (if x.status = .mfj then 400000 else 200000) := by
    cases x.status <;> decide +kernel
  simp only [lose,D.ctcReduction,D.ceilDiv,D.pos,Option.some.injEq,f]
  omega
theorem alternative_payroll_base (x : Children) :
    D.actcEarnedAmount (counts x) x.earned x.socialSecurityTaxes x.eicAllowed = limitedEarned x := by
  simp only [D.actcEarnedAmount,counts,D.pctRound,D.actcRateBp,D.actcEarnedFloor,D.pos,roundDollar,limitedEarned]
  omega
def Awarded (x : Children) (p : Int × Int) :=
  let after := max 0 (2200*(x.qualifyingCTC:Int)+500*x.qualifyingODC-lose x)
  let ceiling := min (max 0 (2200*(x.qualifyingCTC:Int)-lose x)) (1700*x.qualifyingCTC)
  p.1 = min after (max 0 x.taxRoom) ∧
  p.2 = (if x.elect911 then 0 else min ceiling (min (limitedEarned x) (after-p.1))) ∧
  p.2 = printedChild x
theorem unused_child_amount (x : Children) (p : Int × Int) :
    childAmount x = some p ↔ Awarded x p := by
  cases p
  simp only [childAmount,actc,D.actcStatute,alternative_payroll_base]
  simp only [Awarded,used,
     D.ctcNonrefundable,D.actcCapA,D.ctcAfterPhaseout,D.ctcTentative,D.ctcPerChild,D.odcPerDependent,
     D.actcPerChildCap,D.pos,counts,lose]
  grind
theorem not_more_than_credit (x : Children) (p : Int × Int) (h : childAmount x = some p) :
    p.1+p.2 ≤ available x ∧ p.2 ≤ 1700*x.qualifyingCTC := by
  have a := (unused_child_amount _ _).mp h
  simp only [Awarded,available,D.ctcAfterPhaseout,counts,D.ctcTentative,D.ctcPerChild,
      D.odcPerDependent,D.pos,lose] at *
  grind
def mixedChildren (agi : Nat) : Children := ⟨.single,1,1,agi,0,30000,3000,0,false⟩
end TaxLaw.ParentLaw
