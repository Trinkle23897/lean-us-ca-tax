import TaxLaw.ReceiptReturns
import TaxLaw.MortgageRecapture
namespace TaxLaw.FinancingLaw
open Lean
open Issue
deriving instance Repr,ToJson,FromJson for Event,LoanProgram
-- The return computes an ordinary disposition, the exceptional
-- carryover to a §1041 transferee is a separate legal effect.
def subsidizedTax (x : Event) :=
 if x.debt.testing.valid && x.disposed.valid && x.debt.testing.stamp<x.disposed.stamp &&
    x.debt.paidOff.all (fun d=>d.valid && d.stamp>x.debt.testing.stamp && d.stamp≤x.disposed.stamp)
 then some (billed x) else none
def CoveredSale (x : Event) : Prop :=
 x.debt.taxpayerLiable ∧ x.debt.qualifiedBondOrCredit25Allowed ∧ ¬x.debt.solelyHomeImprovement ∧
 ¬x.death ∧ ¬x.timelyReplacementResidenceSameSiteAfterCasualty ∧
 x.disposed.stamp ≤ (ISO.afterMonths x.debt.testing 108).stamp
theorem nine_year_sale (x : Event) :
 required x=true ↔ CoveredSale x := by simp [required,CoveredSale];grind
def permittedTax (x : Event) : Nat :=
 let l:=x.debt
 let amount:=l.highestBalance*holding l.testing x.disposed l.paidOff*
       incomePct x.modifiedIncome l.qualifyingIndexed
 (min (80000*x.specialBasisGain) amount + 80000)/160000
theorem lesser_of_half_gain (x : Event) (v : Nat) :
 subsidizedTax x=some v ↔ x.disposed.valid ∧ x.debt.testing.valid ∧ x.debt.testing.stamp<x.disposed.stamp ∧
 (∀ d, x.debt.paidOff=some d → d.valid ∧ x.debt.testing.stamp<d.stamp ∧ d.stamp≤x.disposed.stamp) ∧
 (CoveredSale x → v=permittedTax x) ∧ (¬CoveredSale x → v=0) ∧ 2*v≤x.specialBasisGain+1 := by
 have b:=cap_sale x
 have k:=nine_year_sale x
 have f : (CoveredSale x → billed x=permittedTax x) ∧ (¬CoveredSale x → billed x=0) := by
    simp [billed,permittedTax,k,Nat.min_comm];grind
 cases e:x.debt.paidOff <;> simp [subsidizedTax,e] <;> grind
-- The ordinary schedule and the Form 8828 repayment worksheet.
-- Use *ceiling* years between each pair of dates on the worksheet.
def periods (x : Event) := holding x.debt.testing x.disposed x.debt.paidOff
def AfterPay (x : Event) (d : Date) : Prop :=
 x.debt.paidOff=some d ∧ upYears x.debt.testing d≤4 ∧ d.stamp<x.disposed.stamp
theorem reduced_over_five (x : Event) (v : Nat) :
 some (periods x)=some v ↔
 (∀ d, AfterPay x d → v=4*(upYears x.debt.testing d)*(6-upYears d x.disposed)) ∧
 (¬(∃ d,AfterPay x d) → v=unadjusted (upYears x.debt.testing x.disposed)) := by
 cases h:x.debt.paidOff <;>simp [AfterPay,periods,holding,h,Option.filter] <;> grind
theorem annual_schedule :
 (List.range 9).map (fun n=>unadjusted (n+1))=[20,40,60,80,100,80,60,40,20] := by decide +kernel
def testingStamp (x : Nat × Nat) := max x.1 x.2
theorem first_concurrence (x : Nat × Nat) (v : Nat) :
 some (testingStamp x)=some v ↔
 x.1≤v ∧ x.2≤v ∧ (∀ d, x.1≤d → x.2≤d → v≤d) := by
 simp only [Option.some.injEq,testingStamp]
 constructor
 · rintro rfl;refine ⟨by omega,by omega,?_⟩;intros;omega
 · rintro ⟨h,j,k⟩
   have:=k (max x.1 x.2) (by omega) (by omega);omega
end TaxLaw.FinancingLaw
