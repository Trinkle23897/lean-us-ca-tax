import TaxLaw.PeriodAndProtection
namespace TaxLaw.ProtectedLaw
open Lean
-- Formal foster arrangements. Separately designated Medicaid
-- waiver payments require independent Notice 2014-7 analysis.
inductive License
 | stateOrSubdivision | designatedEntity | noAuthority
 deriving DecidableEq,Repr,ToJson,FromJson
inductive PlacementBody
 | publicAgency
 | authorized (licensedOrCertifiedBy : License) (toMakePaymentsUnderThisProgram : Bool)
 | other
 deriving DecidableEq,Repr,ToJson,FromJson
def accepted : PlacementBody → Bool
 | .publicAgency => true
 | .authorized l ok => ok && l != .noAuthority
 | .other => false
def Recognized (b : PlacementBody) : Prop :=
 b∈[.publicAgency,.authorized .designatedEntity true,.authorized .stateOrSubdivision true]
theorem placing_or_paying (b : PlacementBody) : accepted b ↔ Recognized b := by
 cases b with
 | authorized l a => cases l <;> simp [Recognized,accepted]
 | publicAgency | other => simp [Recognized,accepted]

structure FosterCase where
 stateOrMunicipalFosterProgram : Bool
 placedBy : PlacementBody
 paidBy : PlacementBody
 placedResidesAndCaredForInHomeOfProvider : Bool
 paidForOrdinaryCare : Bool
 additionalCareForPhysicalMentalOrEmotionalCondition : Bool
 stateDeterminedNeedForExtraPayment : Bool
 payerDesignatedItAsAdditionalCare : Bool
 age : Nat
 deriving Repr,ToJson,FromJson
-- First value denotes ordinary or additional. Second is
-- maximum persons for this age and payment class per home.
def fosterRule (x : FosterCase) : Option (Bool × Option Nat) :=
 if !(x.stateOrMunicipalFosterProgram && accepted x.placedBy && accepted x.paidBy &&
      x.placedResidesAndCaredForInHomeOfProvider) then none
 else if x.paidForOrdinaryCare then some (false,if x.age<19 then none else some 5)
 else if x.stateDeterminedNeedForExtraPayment && x.payerDesignatedItAsAdditionalCare &&
      x.additionalCareForPhysicalMentalOrEmotionalCondition
      then some (true,if x.age<19 then some 10 else some 5) else none
theorem type_and_age (x : FosterCase) (v : Bool × Option Nat) :
 fosterRule x=some v ↔ Recognized x.placedBy ∧ Recognized x.paidBy ∧
   x.placedResidesAndCaredForInHomeOfProvider ∧ x.stateOrMunicipalFosterProgram ∧
 ((x.paidForOrdinaryCare ∧ v.1=false) ∨
  (¬x.paidForOrdinaryCare ∧ x.additionalCareForPhysicalMentalOrEmotionalCondition ∧
   x.stateDeterminedNeedForExtraPayment ∧ x.payerDesignatedItAsAdditionalCare ∧ v.1)) ∧
 v.2=(if x.age≥19 then some 5 else if v.1 then some 10 else none) := by
 rcases v with ⟨b,v⟩
 cases b <;> simp [fosterRule,placing_or_paying] <;> grind
def placementAt (a : Nat) : FosterCase :=
 ⟨true,.authorized .designatedEntity true,.publicAgency,true,false,true,true,true,a⟩
end TaxLaw.ProtectedLaw
