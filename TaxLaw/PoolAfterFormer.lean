import TaxLaw.OldRentalDeduction
namespace TaxLaw.BarrierLaw
open Lean
open Passive
structure Portfolio where
 claimant : Claimant
 modifiedFederal : Nat
 places : List RentalYear
 deriving Repr,FromJson,ToJson
structure Used where
 rows : List RentalLine
 line6 : Nat
 pooled : Pool
 entersReturn : Int
 deriving Repr,DecidableEq,ToJson
def pooling (ca : Bool) (x : Portfolio) : Used :=
 let rows:=x.places.map (rentalLine ca)
 let w:=allocate x.claimant x.modifiedFederal (rows.map RentalLine.pool)
 ⟨rows,x.modifiedFederal,w,(rows.map RentalLine.nonpassive).sum+w.result.netAllowed⟩

theorem by_activity (ca : Bool) (xs : List RentalYear) :
 let rs:=xs.map (rentalLine ca)
 (rs.map RentalLine.nonpassive).sum+
   ((rs.map RentalLine.pool).map PassiveItem.profitOrLossAfterPrior).sum =
 (xs.map booked).sum+(rs.map earlyHeld).sum := by
 induction xs with
 | nil => simp
 | cons a t ih =>
   have h:=four_entries ca a
   simp only [List.map_cons,List.sum_cons]; omega
def Balanced (ca : Bool) (x : Portfolio) (v : Used) :=
 v.rows=x.places.map (rentalLine ca) ∧ v.line6=x.modifiedFederal ∧
 v.pooled=allocate x.claimant v.line6 (v.rows.map RentalLine.pool) ∧
 v.entersReturn=(x.places.map booked).sum+(v.rows.map earlyHeld).sum+
                   v.pooled.suspendedByActivity.sum
theorem entire_pool (ca : Bool) (x : Portfolio) (v : Used) :
 some (pooling ca x)=some v ↔ Balanced ca x v := by
 let rows:=x.places.map (rentalLine ca)
 let items:=rows.map RentalLine.pool
 let p:=allocate x.claimant x.modifiedFederal items
 have a:=by_activity ca x.places
 have b: p.suspendedByActivity.sum=p.result.passiveOnlySuspended:=
   (pooled_dollars _ _ _).2
 let sum:=fun it:List PassiveItem=>(it.map PassiveItem.profitOrLossAfterPrior).sum
 let active:=sum (items.filter PassiveItem.realtyWithActiveAllApplicableYears)
 have c:= (rental_limits x.claimant x.modifiedFederal active (sum items-active)).1
 change p.result.netAllowed=active+(sum items-active)+p.result.passiveOnlySuspended at c
 change (rows.map RentalLine.nonpassive).sum+sum items=(x.places.map booked).sum+(rows.map earlyHeld).sum at a
 have d:(rows.map RentalLine.nonpassive).sum+p.result.netAllowed =
   (x.places.map booked).sum+(rows.map earlyHeld).sum+p.suspendedByActivity.sum:=by omega
 change some (Used.mk rows x.modifiedFederal p _)=some v ↔ _
 constructor
 · intro h
   cases Option.some.inj h
   exact ⟨rfl,rfl,rfl,d⟩
 · cases v
   dsimp only [Balanced]
   rintro ⟨rfl,rfl,rfl,rfl⟩
   exact congrArg (fun n=>some (Used.mk rows x.modifiedFederal p n)) d
def twoProperties (pro : Bool) : Portfolio :=
 ⟨.ordinary,175000,[formerSample pro 24000,
   ⟨2,normal (-19000),0,pro,false,false⟩]⟩
end TaxLaw.BarrierLaw
