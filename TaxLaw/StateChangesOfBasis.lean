import TaxLaw.ChangingAssetValues
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (CAEvent CAChange)
def dateOfStamp (n : Nat) : California.Date := ⟨n/10000,n/100%100,n%100⟩
def stateDelta (e : CAEvent) :=
 match e with
 | .special (.cleanFuel d n) =>
    if (dateOfStamp d).valid && n≤0 then ordinaryChange (Disposition.corporateDelta e) else none
 | _=>ordinaryChange (Disposition.corporateDelta e)
def StateAdjusted : CAEvent → Int → Prop
 | .capital n paid,v=>v=if paid then 0 else n
 | .wear c y s d a cap,v=>
    let base:=if (c ∧ y<1928) ∨ (¬c ∧ y<1937) then s else max a d
    v= -(if c then min base (cap.getD base) else base : Nat)
 | .exemptDistribution n old,v=>v=if old then 0 else -(n:Int)
 | .bond c e a b z,v=>v= -(if c then (a:Int) else if e then b else z)
 | .pledged a b,v=>v+b=(a:Int)
 | .mine616or617OrResearch24366 t a,v=>v= -(max a t:Int)
 | .former1044 n,v=>v= -(n:Int)
 | .special (.fee k),v=>k∈[51061,51093,51142] ∧ v=0
 | .special (.specialDeducted k n),v=>k∈["24356.2","24356.3","24356.4"] ∧ v= -(n:Int)
 | .special (.salesAcquisition k),v=>k ∧ v=0
 | .special (.cleanFuel d n),v=>(dateOfStamp d).valid ∧ d>19930630 ∧ n≤0 ∧ v=n
 | _,_=>False
theorem corporate_events (f : CAEvent) (v : Int) :
 stateDelta f=some v ↔ StateAdjusted f v := by
 cases f
 case wear c y s d a cap=>
    cases c <;> simp [stateDelta,Disposition.corporateDelta,Disposition.stateWear,ordinaryChange,StateAdjusted,Nat.max_comm,eq_comm]
 case special x=>
    cases x <;>simp [stateDelta,Disposition.corporateDelta,Disposition.supplement,Disposition.openFees,ordinaryChange,StateAdjusted] <;>grind
 all_goals simp [stateDelta,Disposition.corporateDelta,Disposition.change,ordinaryChange,StateAdjusted];grind

-- Each predecessor has a signed adjustment for its holding period.
-- An unverified predecessor value stops the computation.
def stepsFrom (n : Int) : List (Option Int) → Option (List Int)
 | []=>some [n]
 | none::_=>none
 | (some d)::tail=>(stepsFrom (n+d) tail).map (n::·)
inductive ChangesSince : Int → List (Option Int) → List Int → Prop
 | start (n) : ChangesSince n [] [n]
 | advance (n d q rest ys) : q-n=d → ChangesSince q rest ys → ChangesSince n (some d::rest) (n::ys)
theorem periods_in_order (n : Int) (xs : List (Option Int)) (ys : List Int) :
 stepsFrom n xs = some ys ↔ ChangesSince n xs ys := by
 induction xs generalizing n ys with
 | nil=>simp [stepsFrom];constructor
        · rintro rfl;exact .start n
        · intro h;cases h;rfl
 | cons x xs ih=>
   cases x with
   | none=>simp [stepsFrom];intro h;cases h
   | some d=>
     constructor
     · simp only [stepsFrom,Option.map_eq_some_iff]
       rintro ⟨a,e,rfl⟩
       exact .advance _ _ _ _ a (by omega) ((ih ..).mp e)
     · intro h; cases h with
       | advance _ _ q _ rest a t=>rw [stepsFrom,show n+d=q by omega,(ih ..).mpr t];rfl
structure Chain where
 substituted : Bool
 original : Nat
 priorPeriods : List (Option Int)
 current : Option Int
 deriving ToJson,FromJson,Repr
def withPrior (p : Chain) :=
 if p.substituted then stepsFrom p.original (p.priorPeriods++[p.current]) else none
theorem adjustments_not_skipped (p : Chain) (v : List Int) :
 withPrior p=some v ↔ p.substituted ∧ ChangesSince p.original (p.priorPeriods++[p.current]) v := by
 cases h:p.substituted <;>simp [withPrior,h,periods_in_order]
def stockRecord : Chain:=⟨true,40000,[some (-5000),some 750],some (-2000)⟩
end TaxLaw.ReplacementLaw
