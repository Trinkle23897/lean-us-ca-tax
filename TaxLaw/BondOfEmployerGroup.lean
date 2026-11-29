import TaxLaw.TablesAndContractValue
import TaxLaw.PayrollAgency
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
open Conform (requiredBondCents precedingBondBasisYear)
/-- One entry per member of the §414(b)/(c) group in cents. Use
    only when liability under the normal §3511 basis is established. -/
structure SecurityForTaxes where
 onDay : Date
 yearOfLiability : Nat
 memberLiabilitiesInCents : List Nat
 entireGroupAndRequiredAmountsVerified : Bool
 acceptableBondPostedInCents : Option Nat
 deriving Repr,ToJson,FromJson
def Enough (liability posted : Nat) :=
 5000000 ≤ posted ∧ (100000000 ≤ posted ∨ liability ≤ 20*posted)
theorem smallest_whole_cent (liability posted : Nat) :
 requiredBondCents liability ≤ posted ↔ Enough liability posted := by
 unfold requiredBondCents Enough; omega
def secure (x : SecurityForTaxes) : Option (Nat × Bool) :=
 if !x.onDay.valid || x.onDay.year<2016 || !x.entireGroupAndRequiredAmountsVerified ||
     x.memberLiabilitiesInCents.isEmpty || x.yearOfLiability != precedingBondBasisYear x.onDay then none else
 let b:=requiredBondCents x.memberLiabilitiesInCents.sum
 some (b,x.acceptableBondPostedInCents.any (·≥b))
theorem calendar_and_group (x : SecurityForTaxes) (v : Nat × Bool) :
 secure x=some v ↔ x.onDay.valid ∧ x.onDay.year≥2016 ∧ x.entireGroupAndRequiredAmountsVerified ∧
 x.memberLiabilitiesInCents≠[] ∧
 (if x.onDay.month≤3 then x.yearOfLiability+2=x.onDay.year else x.yearOfLiability+1=x.onDay.year) ∧
 (∀ m, Enough x.memberLiabilitiesInCents.sum m ↔ v.1≤m) ∧
 (v.2=true ↔ ∃ m,x.acceptableBondPostedInCents=some m ∧ Enough x.memberLiabilitiesInCents.sum m) := by
 let b:=requiredBondCents x.memberLiabilitiesInCents.sum
 have spec (n : Nat) : (∀ m,Enough x.memberLiabilitiesInCents.sum m ↔ n≤m) ↔ b=n := by
   simp only [←smallest_whole_cent]
   constructor
   · intro h; exact Nat.le_antisymm ((h n).mpr (Nat.le_refl n)) ((h b).mp (Nat.le_refl b))
   · rintro rfl;exact fun _ => Iff.rfl
 rw [spec]
 simp only [←smallest_whole_cent]
 unfold secure precedingBondBasisYear b
 cases v;cases a:x.acceptableBondPostedInCents <;> simp <;>grind
def springBond (newPeriod : Bool) : SecurityForTaxes :=
 if newPeriod then ⟨⟨2025,4,1⟩,2024,[100000000,90000001],true,some 9500000⟩
 else ⟨⟨2025,3,31⟩,2023,[80000000,20000000],true,some 9500000⟩
end TaxLaw.DefinitionLaw
