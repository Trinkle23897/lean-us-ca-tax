import TaxLaw.ExemptFundingTerms
namespace TaxLaw.BondLaw
open Lean
open California (Date)
-- One uninterrupted spell in which no mortgagor who received
-- financing occupies the residence as their principal residence.
-- The period is half-open. Without a return, 'past' is just the
-- first date beyond the evidence. Do not clear an immature spell.
structure Absent where
 taxExemptQualifiedResidenceFinancing : Bool
 start : Date
 past : Date
 mortgagorReturned : Bool
 accrued : Date
 interest : Nat
 reliefGrantedForHardshipAndCircumstancesBeyondControl : Nat
 deriving Repr,FromJson,ToJson
def anniversary (x : Absent) := ISO.afterMonths x.start 12
def wellDated (x : Absent) :=
 x.start.valid && x.past.valid && x.accrued.valid && (anniversary x).valid && x.start.stamp<x.past.stamp
def lapse (x : Absent) : Option Nat :=
 if !wellDated x then none
 else if !x.taxExemptQualifiedResidenceFinancing || x.accrued.stamp<x.start.stamp then some 0
 else if x.past.stamp≤x.accrued.stamp || x.past.stamp<(anniversary x).stamp then
   if x.mortgagorReturned then some 0 else none
 else some (x.interest-x.reliefGrantedForHardshipAndCircumstancesBeyondControl)
theorem retroactive_lapse (x : Absent) (v : Nat) :
 lapse x=some v ↔ wellDated x ∧
 (if x.taxExemptQualifiedResidenceFinancing ∧ x.start.stamp≤x.accrued.stamp then
   if x.accrued.stamp<x.past.stamp ∧ (anniversary x).stamp≤x.past.stamp then
       v+min x.interest x.reliefGrantedForHardshipAndCircumstancesBeyondControl=x.interest
   else x.mortgagorReturned ∧ v=0
 else v=0) := by simp [lapse];grind
structure LapsedRental where
 purportedExemptPrivate142a7 : Bool
 failed142dOrApplicableRefundedPredecessor : Bool
 firstOfFailureTaxYear : Nat
 accrued : Nat
 meetsAgain : Option Nat
 deriving Repr,FromJson,ToJson
def rentalBar (x : LapsedRental) :=
 x.purportedExemptPrivate142a7 && x.failed142dOrApplicableRefundedPredecessor &&
 x.accrued≥x.firstOfFailureTaxYear && !x.meetsAgain.any (· < x.accrued)
theorem back_to_start (x : LapsedRental) (v : Bool) :
 some (rentalBar x)=some v ↔ (v ↔ x.firstOfFailureTaxYear≤x.accrued ∧
 (∀ d, x.meetsAgain=some d → x.accrued≤d) ∧ x.purportedExemptPrivate142a7 ∧
 x.failed142dOrApplicableRefundedPredecessor) := by
 cases h:x.meetsAgain <;>simp [rentalBar,h,ExclusionLaw.sameAnswer v] <;>grind
def away (day : Nat) : Absent :=
 ⟨true,⟨2024,4,2⟩,⟨2025,4,day⟩,true,⟨2024,4,2⟩,700,100⟩
end TaxLaw.BondLaw
