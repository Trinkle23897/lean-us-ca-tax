import TaxLaw.NetBenefits
namespace TaxLaw.ReceiptsLaw
open Lean
open TaxCode.Individual Benefits
structure Lump where
  base : BenefitTax
  election : Option Election
  authorizedFilingOrChange : Bool
  deriving Repr,ToJson,FromJson
def paymentBase (x : BenefitTax) : Household :=
  {filing:=x.filing, head:={age:=60},taxExemptInterest:=x.taxFreeInterest,socialSecurity:=net x.paid}
def alternative (x : BenefitTax) (e : Election) :=
   alternate40 e (paymentBase x) x.apartAllYear x.agiWithout86_85c_135_137_221_911_931_933
def checkedElection (x : Lump) := x.authorizedFilingOrChange && x.election.all (valid · (paymentBase x.base))
def taxablePart (ca : Bool) (x : Lump) :=
  if !checkedElection x then none
  else some (if ca then (0:Int) else
    match x.election with
    | none => roundDollar (ordinary x.base) 40
    | some e => min (roundDollar (ordinary x.base) 40) (roundDollar (alternative x.base e) 40))
def smallest (x : Lump) := min (ordinary x.base) ((x.election.map (alternative x.base)).getD (ordinary x.base))
theorem permitted_inclusion (ca : Bool) (x : Lump) (n : Int) :
   taxablePart ca x = some n ↔ checkedElection x ∧
     (if ca then n = 0 else 40*n-20 ≤ smallest x ∧ smallest x < 40*n+20) := by
  cases ca <;> cases k : x.election <;>
   simp [taxablePart,smallest,k,roundDollar] <;> grind
theorem full_lump_limit (x : Lump) (n : Int) (h : taxablePart false x = some n) :
   0 ≤ n ∧ n ≤ (34*(net x.base.paid:Int)+20)/40 ∧
      taxablePart true x = some 0 := by
  have k := (permitted_inclusion false _ _).mp h
  have t := (provisional_income x.base _).mp rfl
  have z : 0 ≤ smallest x := by
    have r (b a i m : Int) (low : b ≤ a) (nonneg : 0 ≤ i) : 0 ≤ A.taxableSS40 b a i m := by
      unfold A.taxableSS40;dsimp;omega
    have g := (A.base_le_adjusted x.base.filing x.base.apartAllYear).2
    have u : 0 ≤ ordinary x.base := r _ _ _ _ g (by omega)
    have w (e : Election) : 0 ≤ alternative x.base e := by
      have s : 0 ≤ (e.years.map increase40).sum := by
        induction e.years with
        | nil => simp
        | cons p ps ih => simp only [List.map_cons,List.sum_cons,increase40] at *;omega
      exact Int.add_nonneg (r _ _ _ _ g (by omega)) s
    cases v : x.election with
    | none => simp [smallest,v,u]
    | some k => have l := w k; simp only [smallest,v,Option.map_some,Option.getD_some];omega
  have w : smallest x ≤ ordinary x.base := by unfold smallest;omega
  refine ⟨?_,?_,(permitted_inclusion true _ _).mpr ⟨k.1,rfl⟩⟩ <;>
    simp only [Bool.false_eq_true,↓reduceIte] at *
  · omega
  simp only [Brackets,limits_from_filing, net] at *
  omega
inductive Railroad where
 | benefits86 | additional72r | railroadSickPay | modern105hTest | other
 deriving Repr,DecidableEq,ToJson,FromJson
-- The RTC describes railroad sick pay. A numbering change alone
-- does not identify that subject with modern §105(h).
def disallowed (x : Railroad) : Option Bool :=
  if x = .modern105hTest then none else some (x != .other)
theorem subjects_named (x : Railroad) (b : Bool) :
   disallowed x = some b ↔ x ≠ .modern105hTest ∧
     (b = true ↔ x = .benefits86 ∨ x = .additional72r ∨ x = .railroadSickPay) := by
   cases x <;> cases b <;> decide +kernel
def paidToTerry (elect : Bool) : Lump :=
  ⟨⟨.single,false,25500,0,⟨11000,0,0,0⟩⟩,(terry elect).lumpSum?,true⟩
end TaxLaw.ReceiptsLaw
