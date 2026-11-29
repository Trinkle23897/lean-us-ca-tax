import TaxLaw.DividendsOnBothReturns
namespace TaxLaw.ReplacementLaw
open Lean
structure AdditionalDividend where
 exDay : Nat
 amount : Nat
 sameStock : Bool
 sameTaxpayer : Bool
 thisBasisFromOther : Bool
 otherBasisFromThis : Bool
 deriving Repr,ToJson,FromJson
def related (p : AdditionalDividend) :=
 p.sameStock && (p.sameTaxpayer || p.thisBasisFromOther || p.otherBasisFromThis)
def forOneShare (ps : List AdditionalDividend) :=
 (ps.filter related).map fun d=>(d.exDay,d.amount)
def EachDividend : List AdditionalDividend → List (Nat × Nat) → Prop
 | [],ys=>ys=[]
 | p::ps,ys=>
    if p.sameStock ∧ (p.sameTaxpayer ∨ p.thisBasisFromOther ∨ p.otherBasisFromThis) then
      ∃ rest, ys=(p.exDay,p.amount)::rest ∧ EachDividend ps rest
    else EachDividend ps ys
theorem predecessor_and_successor (ps : List AdditionalDividend) (v : List (Nat × Nat)) :
 some (forOneShare ps)=some v ↔ EachDividend ps v := by
 simp only [Option.some.injEq]
 induction ps generalizing v with
 | nil=>simp [forOneShare,EachDividend,eq_comm]
 | cons p ps ih=>
   have ok : related p ↔ p.sameStock ∧ (p.sameTaxpayer ∨ p.thisBasisFromOther ∨ p.otherBasisFromThis):=by
     simp [related,or_assoc]
   by_cases h:related p
   · have : forOneShare (p::ps)=(p.exDay,p.amount)::forOneShare ps:=by simp [forOneShare,h]
     simp only [EachDividend,←ok,h,ite_true,this,←ih]
     grind
   · have : forOneShare (p::ps)=forOneShare ps:=by simp [forOneShare,h]
     simp only [EachDividend,←ok,h,this,ih,Bool.false_eq_true,↓reduceIte]
def otherPayments : List AdditionalDividend :=
 [⟨10,300,true,false,false,true⟩,⟨12,400,true,false,true,false⟩,
  ⟨14,500,true,false,false,false⟩,⟨10,300,true,true,false,false⟩]
end TaxLaw.ReplacementLaw
