import TaxLaw.NewInfrastructure
namespace TaxLaw.FinancingLaw
open Lean
open Alt
def Eligible57 (b : Bond) : Prop :=
 exempt103 b ∧ isPrivate b.uses ∧
 ¬beforeReform b.current (augustTest b.uses) ∧
 (∀ d, b.original = some d → ¬beforeReform d b.augustTestOnOriginal) ∧
 b.purpose ≠ .charity501c3 ∧
 (housing b.purpose → b.current.stamp>20080730 → b.original.isSome ∧ ¬b.originalHousingException) ∧
 ((recoveryDate b).year ≤ 2008 ∨ (recoveryDate b).year ≥ 2011)
theorem taxable_preference (b : Bond) (v : Nat) :
 some (preference57 b)=some v ↔
 (Eligible57 b ∧ v=b.interest-b.minimumOnlyDeduction) ∨ (¬Eligible57 b ∧ v=0) := by
 unfold preference57 exception57 Eligible57
 cases b.original <;> simp <;> grind
theorem refunded_date (b : Bond) (v : California.Date) :
 some (recoveryDate b)=some v ↔
 if b.refunded.any (fun d=> 2003 < d.year && d.year < 2009)
 then v=b.current else v=b.original.getD b.current := by
 unfold recoveryDate; cases b.refunded <;> simp <;> grind
def shareInterest (dividend exemptAmountFromSpecified totalExemptAmount : Nat) : Option Nat :=
 if totalExemptAmount=0 || exemptAmountFromSpecified>totalExemptAmount then none
 else some ((dividend*exemptAmountFromSpecified+totalExemptAmount/2)/totalExemptAmount)
def amtDividend (x : Nat × Nat × Nat) := shareInterest x.1 x.2.1 x.2.2
theorem proportion_of_dividend (x : Nat × Nat × Nat) (v : Nat) :
 amtDividend x=some v ↔
 x.2.2>0 ∧ x.2.1≤x.2.2 ∧ v=(x.1*x.2.1+x.2.2/2)/x.2.2 := by
 simp [amtDividend,shareInterest];grind
def august (x : Bond) := beforeReform x.current (augustTest x.uses)
theorem phase_in_august (x : Bond) (v : Bool) :
 some (august x)=some v ↔ (v ↔ x.current.stamp<19860808 ∨
 (x.current.stamp<19860901 ∧ (4*x.uses.privateUse≤x.uses.proceeds ∨ 4*x.uses.paymentOrSecurity≤x.uses.proceeds) ∧
 20*x.uses.privateLoansNotExcepted≤x.uses.proceeds ∧ ¬outputAcquisition x.uses)) := by
 simp [august,beforeReform,augustTest,nonqualified,ExclusionLaw.sameAnswer v];grind
def reissuedIn (previous : Nat) : Bond :=
 {airport 2009 true with original:=some ⟨1999,5,1⟩,refunded:=some ⟨previous,5,1⟩}
theorem previous_bond_matters :
 preference57 (reissuedIn 2003)=130000 ∧ preference57 (reissuedIn 2004)=0 := by decide +kernel
end TaxLaw.FinancingLaw
