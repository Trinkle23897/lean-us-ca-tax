import TaxLaw.ReleaseDatesAndReferences
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Recapture2032)
open ExchangeGainLaw (heirAmount wholeTax)
/-- Section 1016(c) has its own timing and fractional rule. Do not
    enter it as a second integer adjustment in the event ledger. -/
theorem heir_step (x : Recapture2032) (v : Nat × Nat × Bool) :
 heirAmount x=some v ↔
   v.2.1>0 ∧ (v.2.2=true ↔ x.electionByHeir ∧ x.additionalEstateTax>0) ∧
    (v.2.2 → x.additionalEstateTax≤wholeTax x ∧ v.2.1=wholeTax x ∧
       v.1=(x.valueWithoutSpecialUse-x.specialValue)*x.additionalEstateTax) ∧
    (¬v.2.2 → v=(0,1,false)) ∧ oneDelta (.heir x)=none := by
 have k:oneDelta (.heir x)=none:=by simp [oneDelta,Disposition.change,ordinaryChange];grind
 rw [k,eq_self,and_true];exact ExchangeGainLaw.old_interest_date ..
end TaxLaw.ReplacementLaw
