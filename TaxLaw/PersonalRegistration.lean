import TaxLaw.RoadImprovement
namespace TaxLaw.LicenseFees
open SourceReading Procedure Merchants Lean
structure Registration where
 registrationYearIndex : Nat
 classifiedCostCents : Nat
 ordinaryCAResidentPassengerYear : Bool
 personalAssessmentWithoutOverlap : Bool
 assessedVlfDollarsDMV : Nat
 paidVlfDollars : Nat
 otherRegistrationChargesExcludingTif : Nat
 paidDay : Date
 owner : Personal.Input
 deriving Repr,FromJson,ToJson
def currentPaid (x : Registration) :=
 if x.paidDay.year==2025 then x.paidVlfDollars else 0
def withVlf (l : SALT.Ledger) (x : Registration) :=
 {l with annualAdValoremPersonal := l.annualAdValoremPersonal+currentPaid x}
theorem includes_vlf_both (l : SALT.Ledger) (x : Registration) :
 (SALT.split (withVlf l x)).federalBeforeCap=(SALT.split l).federalBeforeCap+currentPaid x ∧
 (SALT.split (withVlf l x)).stateBeforeLimit=(SALT.split l).stateBeforeLimit+currentPaid x := by
 simp only [SALT.split,withVlf,SALT.estimates];omega
theorem other_fees_not_added (l : SALT.Ledger) (x : Registration) (n : Nat) :
 withVlf l {x with otherRegistrationChargesExcludingTif:=n}=withVlf l x := by rfl
structure Taxes where
 midpoint : Nat
 percent : Nat
 valueCents : Nat
 feeDollars : Nat
 improvementDollars : Nat
 listedChargesDollars : Nat
 addedSALT : Nat
 income : Personal.Output
 deriving Repr,ToJson
def registration (x : Registration) : Except String Taxes := do
 if !x.ordinaryCAResidentPassengerYear || !x.personalAssessmentWithoutOverlap ||
   !x.paidDay.valid || x.paidDay.year < 2025 || x.registrationYearIndex==0 then
   throw "Confirm ordinary annual 2025 assessment, personal use, classified cost and payment. Exclude exemptions, refunds and duplicated taxes."
 if x.classifiedCostCents ≥ 9640000 then
   throw "DMV computes MA vehicles separately. Verify assessed and paid personal VLF outside this example."
 let fee := ordinary x.classifiedCostCents x.registrationYearIndex
 if x.assessedVlfDollarsDMV != fee || x.paidVlfDollars > fee then
   throw "Check the DMV vehicle class and assessment. Separate VLF paid from non-VLF charges."
 let middle := midpointDollars x.classifiedCostCents
 let pct := valuePercent false x.registrationYearIndex
 let some tif := improvement 2025 (middle*pct) | throw "Missing date-specific TIF."
 let some l := x.owner.localTaxes? | throw "Provide the other local taxes without these charges."
 let income ← Personal.calculate {x.owner with localTaxes? := some (withVlf l x)}
 return ⟨middle,pct,middle*pct,fee,tif,fee+tif+x.otherRegistrationChargesExcludingTif,currentPaid x,income⟩
def car (paidNextYear : Bool) : Registration :=
 ⟨1,6000000,true,true,391,391,100,if paidNextYear then ⟨2026,1,1⟩ else ⟨2025,12,31⟩,
  (SpecialAssets.sameAmount 0).owner⟩
def anniversary : Registration :=
 { car false with registrationYearIndex:=2,assessedVlfDollarsDMV:=352,paidVlfDollars:=352 }
theorem later_payment_not_2025 (x : Registration) (h : x.paidDay.year≠2025) (l : SALT.Ledger) :
 withVlf l x = l := by simp [withVlf,currentPaid,h]
end TaxLaw.LicenseFees
