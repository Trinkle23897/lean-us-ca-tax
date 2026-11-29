import TaxLaw.HistoricalStockBasis
import TaxLaw.Conversion
import TaxLaw.BasisChanges
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (Display CAChange Recapture2032)
deriving instance Repr,ToJson,FromJson for Display,Recapture2032,CAChange
def poster (q : Display) := Disposition.displayElection .individualCA q
theorem expense_no_bar (q : Display) (v : Bool) :
 poster q=some v ↔ (v=true ↔ q.rigidPermanentPublicAd ∧ q.timelyElection ∧
    (q.revokeRequested → ¬q.agencyConsent)) := by
 cases v <;>simp [poster,Disposition.displayElection] <;>grind
theorem no_federal_veto (q : Display) :
 poster q=poster {q with federal179:= !q.federal179} := by
 simp [poster,Disposition.displayElection]
def addToBasis (x : CAChange) :=
 match Disposition.supplement false x with
 | .ordinary n=>some n | _=>none
def added (x : CAChange) (n : Int) : Prop :=
 match x with
 | .explorationFormer17689 b a=>n= -(max b a:Int)
 | .specialDeducted k p=>k∈["17252.5","17265","17266"] ∧ n= -(p:Int)
 | .fee k=>k∈[51061,51093,51142] ∧ n=0
 | .salesAcquisition t=> t ∧ n=0
 | .opportunityZone38=>n=0
 | .cleanFuel d z=>d>19930630 ∧ n=z
 | .estateIncrease _=>False
theorem own_adjustments (x : CAChange) (n : Int) :
 addToBasis x=some n ↔ added x n := by
 cases x <;> simp [addToBasis,Disposition.supplement,added,Disposition.openFees,Disposition.change] <;>grind
def easementFee (k : Nat) := if Disposition.openFees k then some (0:Int) else none
theorem three_fees (k : Nat) (n : Int) :
 easementFee k=some n ↔ k∈[51061,51093,51142] ∧ n=0 := by simp [easementFee,Disposition.openFees];grind

/-- Apply to the converted/exchanged interest if applicable. Return
    the numerator and denominator of the increase immediately before
    disposition plus the election/interest consequence. -/
def wholeTax (x : Recapture2032) := x.wholeTaxDifferenceIfPartial.getD x.additionalEstateTax
def heirAmount (x : Recapture2032) :=
 let t:=x.additionalEstateTax
 if !x.electionByHeir || t==0 then some (0,1,false)
 else if t≤wholeTax x then some ((x.valueWithoutSpecialUse-x.specialValue)*t,wholeTax x,true) else none
theorem old_interest_date (x : Recapture2032) (v : Nat × Nat × Bool) :
 heirAmount x=some v ↔
   v.2.1>0 ∧ (v.2.2=true ↔ x.electionByHeir ∧ x.additionalEstateTax>0) ∧
     (v.2.2 → x.additionalEstateTax≤wholeTax x ∧ v.2.1=wholeTax x ∧
       v.1=(x.valueWithoutSpecialUse-x.specialValue)*x.additionalEstateTax) ∧
     (¬v.2.2 → v=(0,1,false)) := by
 rcases v with ⟨a,b,c⟩
 simp [heirAmount];grind
def billboard : Display := ⟨true,true,false,false,true,true⟩
end TaxLaw.ExchangeGainLaw
