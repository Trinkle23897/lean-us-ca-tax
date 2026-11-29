import TaxLaw.AnnualMinimumBrackets
namespace TaxLaw.MinimumLaw
open Lean
open TaxCode.Individual
/-- Income and exemption in sixteenths. This preserves the
    interaction of the MFS increase and the exemption reduction. -/
def add16 (b : Band) (s : Schedule) (a : Int) :=
 if s=.living .mfs then min (16*b.basic) (16*max 0 (a-phaseEnd b)/b.step) else 0
def free16 (b : Band) (i : Int) :=
 max 0 (16*b.basic-max 0 (i-16*b.begins)/b.step)
structure Amount where
 increase16 : Int
 exemption16 : Int
 excess16 : Int
 deriving Repr,ToJson,DecidableEq
def afterReduction (b : Band) (s : Schedule) (a : Int) : Amount :=
 let k:=add16 b s a
 let i:=16*a+k
 let e:=free16 b i
 ⟨k,e,max 0 (i-e)⟩
def exemptionNow (old : Bool) (p : Nat × Schedule × Int) :=
 (federalParameters old (p.1,p.2.1)).map (fun b => afterReduction b p.2.1 p.2.2)
theorem valid_band_and_amount (old : Bool) (p : Nat × Schedule × Int) (v : Amount) :
 exemptionNow old p=some v ↔ ∃ b,federalParameters old (p.1,p.2.1)=some b ∧
   v.increase16=add16 b p.2.1 p.2.2 ∧ v.exemption16=free16 b (16*p.2.2+v.increase16) ∧
   v.excess16=max 0 (16*p.2.2+v.increase16-v.exemption16) := by
 unfold exemptionNow;cases v;simp [Option.map_eq_some_iff,afterReduction];grind
theorem zero_at_published_end (newTable : Bool) (s : Schedule) (raw : Int) :
 let v:=afterReduction (figures newTable s) s raw
 (v.exemption16=0 ↔ publishedEnd newTable s≤raw) ∧
 (v.increase16>0 ↔ s=.living .mfs ∧ publishedEnd newTable s<raw) := by
 obtain ⟨pos,d,eq⟩:=full_phaseout_tables newTable s
 rw [←eq]
 simp only [afterReduction,free16,add16,phaseEnd]
 rcases d with h|h <;> rw [h] <;> by_cases a:s=.living .mfs <;>
   simp only [a,↓reduceIte,false_and,true_and,iff_false] at * <;> omega
theorem same_excess_on_6251 (f : Filing) (a : Int) :
 (afterReduction (figures false (.living f)) (.living f) a).excess16 =
    C.taxableExcessQ f a := by
 have k : add16 (figures false (.living f)) (.living f) a = C.mfsAddBackQ f a := by
   simp only [add16,figures,Schedule.living.injEq,phaseEnd,C.mfsAddBackQ,C.amtZeroPoint]
   split <;>omega
 simp only [afterReduction,k]
 rfl
theorem same_excess_on_1041 (a : Int) :
 (afterReduction (figures false .estateTrust) .estateTrust a).excess16=Alt.excessEstate16 a := by
 simp [afterReduction,figures,add16,free16,Alt.excessEstate16];omega
end TaxLaw.MinimumLaw
