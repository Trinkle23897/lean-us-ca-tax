import TaxLaw.AllocatedTuition
namespace TaxLaw.ExclusionLaw
open Lean
-- Only 2025 school-to-Roth transfers. Annual room is already
-- net of IRA contributions and checked against compensation.
-- Unchanged beneficiary; separately verified five-year history.
def rothRoom (ca : Bool) (x : Pension.School × Nat) : Option Nat :=
 if !x.1.paid.valid2025 || !x.1.opened.valid || x.1.priorRollovers>35000 || x.1.earnings>x.1.amount then none
 else some (if ca then 0 else Pension.cap x.1 x.2)
def MeetsRoth (x : Pension.School) :=
 let endDate:=ISO.afterMonths x.opened 180
 x.unchangedBeneficiaryDirectTransferToOwnRoth && endDate.valid && endDate.stamp≤x.paid.stamp
def EligibleRollover (ca : Bool) (x : Pension.School × Nat) (v : Nat) : Prop :=
 x.1.paid.valid2025 ∧ x.1.opened.valid ∧ x.1.priorRollovers≤35000 ∧ x.1.earnings≤x.1.amount ∧
 (if ca ∨ ¬MeetsRoth x.1 then v=0 else
 v≤x.1.amount ∧ v≤x.1.outsideFiveYears ∧ v≤x.2 ∧ v+x.1.priorRollovers≤35000 ∧
 (v=x.1.amount ∨ v=x.1.outsideFiveYears ∨ v=x.2 ∨ v+x.1.priorRollovers=35000))
theorem anniversary_and_age (ca : Bool) (x : Pension.School × Nat) (v : Nat) :
 rothRoom ca x=some v ↔ EligibleRollover ca x v := by
 have rightYear : x.1.paid.valid2025 → x.1.paid.valid ∧ 2024≤x.1.paid.year := by
   simp [California.Date.valid2025];grind
 have h (a b c d : Nat) : min (min a b) (min c d)=v ↔
    v≤a ∧ v≤b ∧ v≤c ∧ v≤d ∧ (v=a ∨ v=b ∨ v=c ∨ v=d) := by omega
 simp [rothRoom,EligibleRollover,MeetsRoth,Pension.cap];grind

structure Converted where
 programContinuesExemptSubjectToUnrelated : Bool
 capitalNotIncome : Nat
 ordinaryEarnings : Nat
 additionalTaxInAbsenceOfException : Nat
 deriving Repr,ToJson,DecidableEq
def converted (ca : Bool) (x : Pension.School × Nat) : Option Converted :=
 let s:=x.1
 if s.amount>0 && rothRoom false x == some s.amount then
  some ⟨true,s.amount-s.earnings,if ca then s.earnings else 0,
     if ca then Savings.rounded s.earnings 40 else 0⟩ else none
theorem program_unaffected (ca : Bool) (x : Pension.School × Nat) (v : Converted) :
 converted ca x=some v ↔ x.1.amount>0 ∧ EligibleRollover false x x.1.amount ∧
 v.programContinuesExemptSubjectToUnrelated ∧ v.capitalNotIncome+x.1.earnings=x.1.amount ∧
 v.ordinaryEarnings=(if ca then x.1.earnings else 0) ∧
 v.additionalTaxInAbsenceOfException=(v.ordinaryEarnings+20)/40 := by
 cases ca <;> cases v <;> simp [converted,anniversary_and_age,EligibleRollover,Savings.rounded] <;> grind

-- An amount included due to CA K-12 or Roth nonconformity
-- cannot invalidate the fund's own tax status.
def afterNonconformity (x : Plan529 × Nat) := planTax true x.1
theorem independent_program (x : Plan529 × Nat) (v : ExemptProgram) :
 afterNonconformity x=some v ↔ Qualifies529 x.1 ∧ v=.caPITandCorporationsExcept23731 := by
 simp [afterNonconformity,program_itself]
def toRoth (day : Nat) : Pension.School × Nat :=
 (⟨⟨2010,7,6⟩,⟨2025,7,day⟩,true,7900,6000,7000,2600⟩,7000)
end TaxLaw.ExclusionLaw
