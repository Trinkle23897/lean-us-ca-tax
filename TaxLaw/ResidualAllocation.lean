import TaxLaw.TakingABusiness
namespace TaxLaw.ReplacementLaw
open Lean
structure AssignedClass where
 total : Nat
 proRata : Rebuilding.Shares
 deriving DecidableEq,Repr,ToJson
def allocateOrder (amount : Nat) : List (List Nat) → List AssignedClass × Nat
 | []=>([],amount)
 | c::cs=>
    let v:=min amount c.sum
    let (rest,remaining):=allocateOrder (amount-v) cs
    (⟨v,Rebuilding.allocate c v⟩::rest,remaining)
inductive InOrder : Nat → List (List Nat) → List AssignedClass → Nat → Prop
 | final (n) : InOrder n [] [] n
 | step (t next : Nat) (c : List Nat) (cs) (a : AssignedClass) (bs) (v : Nat) :
    next+a.total=t → a.total≤c.sum → (next=0 ∨ a.total=c.sum) →
    a.proRata.denominator=max 1 c.sum → a.proRata.numerators=c.map (·*a.total) →
    a.proRata.numerators.sum=a.total*a.proRata.denominator →
    InOrder next cs bs v → InOrder t (c::cs) (a::bs) v
theorem fill_each_class (n : Nat) (xs : List (List Nat)) (ys : List AssignedClass) (v : Nat) :
 allocateOrder n xs=(ys,v) ↔ InOrder n xs ys v := by
 induction xs generalizing n ys with
 | nil=>
   constructor
   · simp only [allocateOrder,Prod.mk.injEq];rintro ⟨rfl,rfl⟩;exact .final n
   · intro e;cases e;rfl
 | cons c cs ih=>
   constructor
   · intro k
     let a:=min n c.sum
     obtain ⟨r,w⟩:=Prod.mk.inj k
     have v0:(allocateOrder (n-a) cs).2=v:=w
     rw [←r]
     apply InOrder.step _ (n-a)
     · change n-a+a=n;unfold a;omega
     · exact Nat.min_le_right ..
     · change n-a=0 ∨ a=c.sum;unfold a;omega
     · rfl
     · rfl
     · exact (Rebuilding.share_total c a (Nat.min_le_right ..)).1
     · apply (ih _ _).mp;exact Prod.ext rfl v0
   · intro e;cases e with
     | step _ b _ _ r rest _ add lim pick denom nums _ tail=>
       have t:min n c.sum=r.total:=by omega
       have val:Rebuilding.allocate c r.total=r.proRata:=by
         rcases r with ⟨x,⟨d,s⟩⟩;simp [Rebuilding.allocate] at *;grind
       simp only [allocateOrder,t,show n-r.total=b by omega,(ih ..).mpr tail,val]
theorem all_consideration (n v : Nat) (xs : List (List Nat)) (ys : List AssignedClass)
 (h : InOrder n xs ys v) :
 (ys.map (·.total)).sum+v=n ∧ ys.length=xs.length ∧ v=n-(xs.map List.sum).sum := by
 induction h with
 | final=>simp
 | step=>simp;grind
end TaxLaw.ReplacementLaw
