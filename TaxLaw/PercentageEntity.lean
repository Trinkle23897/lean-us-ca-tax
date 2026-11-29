import TaxLaw.PercentageCompany
import TaxLaw.EntityElection
namespace TaxLaw.Portion
open Lean
open Quoted
open California California.Enterprise

def passive (x : SCorporation) := (x.passive.map excessPassive).getD (0,0)
def smallBase (x : SCorporation) :=
  (x.incomeBeforeSpecialDeduction - x.recognizedBuiltInGain - (passive x).1).toNat
def separateTax (x : SCorporation) :=
    portion (passive x).2 (cRate x.financial) + portion x.builtInTaxBase (cRate x.financial)

theorem small_rate (x : SCorporation) :
    let b := smallBase x
    interpret (.percentage ⟨.caml 1 1 2,""⟩) (some true) (observed 150 10000 b) =
      component 3 200 b ∧
    interpret (.percentage ⟨.digits 2 0,""⟩) (some true) (observed 200 10000 b) =
      component 2 100 b ∧
    sCorporate x = max (minimum x.status)
      ((rounded (if x.financial then 7 else 3) 200 b : Int)-x.allowedEntityCredits) +
        800*x.taxableQSubs + separateTax x := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,scalar (by decide) rfl (by decide) rfl,?_⟩
  have equal (f : Bool) (z : Int) :
      portion (pos z) (if f then 350 else 150) = (rounded (if f then 7 else 3) 200 z.toNat : Int) := by
    cases f <;> simp only [Bool.false_eq_true,↓reduceIte,pos,portion,nearest,rounded] <;> omega
  simp only [sCorporate,separateTax,smallBase,passive,equal,Int.add_assoc]

theorem elective_base (e : PassThrough.EntityElection) (renewed first : Bool) :
    let r := StateOwner.outcome renewed first e
    interpret (.percentage ⟨.digits 93 1,""⟩) (some true) (observed 930 10000 r.qualifiedNet) =
      component 93 1000 r.qualifiedNet ∧
    r.additionalTax = rounded 93 1000 r.qualifiedNet ∧
    (¬StateOwner.allowed renewed first e → r.qualifiedNet = 0 ∧ r.additionalTax = 0) := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,rfl,?_⟩
  intro no
  simp [StateOwner.outcome,no,StateOwner.amount]
end TaxLaw.Portion
