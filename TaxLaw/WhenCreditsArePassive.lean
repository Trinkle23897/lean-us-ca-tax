import TaxLaw.SpecialActivelyManaged
namespace TaxLaw.BarrierLaw
open Lean
open Passive
-- Credit entitlement must first be established. The state list
-- has only four items; a reference to a former credit does not
-- extend its operative years. Housing outside the dollar cap
-- still requires review of the other limits.
inductive Forum | federal | individualCA | companyCA
 deriving Repr,DecidableEq,ToJson,FromJson
def creditReference (p : Forum) (k : Credit) : String :=
 match p,k with
 | .companyCA,.research=>"23609" | .companyCA,.clinical=>"23609.5"
 | .companyCA,.housing=>"23610.5" | .companyCA,.targetedJobs=>"23621"
 | .individualCA,.research=>"17052.12" | .individualCA,.targetedJobs=>"17053.7"
 | .individualCA,.clinical=>"former 17057" | .individualCA,.housing=>"17058"
 | .federal,_=>if listed false k then "B other than 27 or D" else ""
 | _,_=>""
def inputCode (p : Forum) (k : Credit) :=
 (creditReference p k,listed (p != .federal) k,p != .federal && k==.housing)
theorem credit_by_forum (p : Forum) (k : Credit) (v : String × Bool × Bool) :
 some (inputCode p k)=some v ↔
 v.1=creditReference p k ∧
 (v.2.1=true ↔ k∈[.research,.targetedJobs,.clinical,.housing] ∨
     (p=.federal ∧ k∈[.rehabilitation,.otherEligibleBOrD])) ∧
 (v.2.2=true ↔ k=.housing ∧ p≠.federal) := by
 rcases v with ⟨r,a,b⟩
 cases p <;>cases k <;>simp [inputCode,listed,eq_comm] <;>intros <;>rfl
-- Line 6, single ordinary taxable income only. Other tax
-- computations (Schedule D, etc.) require another worksheet.
def liabilityAt (ca : Bool) (n : Nat) :=
 (if ca then California.regularTax .single n else TaxCode.Individual.C.line16Tax .single n).toNat
def creditSchedule (ca : Bool) (x : Claims) :=
 if x.filer != .ordinary || x.taxOnPassivePart>liabilityAt ca x.taxable ||
   x.specialLossOnReturn>allowance .ordinary x.modifiedIncome false then none
 else some (creditAmount ca (liabilityAt ca) x)
def SpecialUses (ca : Bool) (x : Claims) (v : Credits) :=
 let capacity:=fun a:Nat=>liabilityAt ca x.taxable-liabilityAt ca (x.taxable-(a-x.specialLossOnReturn))
 let total:=creditTotal x
 let eligible:=total-v.outsideDollarLimit-v.outsideList
 let net:=eligible-v.againstPassive
 x.filer=.ordinary ∧ x.taxOnPassivePart≤liabilityAt ca x.taxable ∧
 x.specialLossOnReturn≤allowance .ordinary x.modifiedIncome false ∧
 v.outsideDollarLimit=(if ca then x.housing+x.olderHousing else 0) ∧
 v.outsideList=(if ca then x.rehab else 0) ∧
 v.againstPassive=min eligible x.taxOnPassivePart ∧
 v.ordinaryAllowance=min (min x.activeRealty (capacity (allowance x.filer x.modifiedIncome false))) net ∧
 v.higherPhaseAllowance=(if ca then 0 else min (net-v.ordinaryAllowance)
   (min (x.olderHousing+x.rehab) (capacity (allowance x.filer x.modifiedIncome true)-v.ordinaryAllowance))) ∧
 v.housingAllowance=(if ca then 0 else min (net-v.ordinaryAllowance-v.higherPhaseAllowance)
   (min x.housing (capacity (headLimit x.filer)-v.ordinaryAllowance-v.higherPhaseAllowance))) ∧
 v.suspended+v.againstPassive+v.ordinaryAllowance+v.higherPhaseAllowance+
    v.housingAllowance+v.outsideDollarLimit+v.outsideList=total
theorem limit_after_loss (ca : Bool) (x : Claims) (v : Credits) :
 creditSchedule ca x=some v ↔ SpecialUses ca x v:=by
 let q:=creditAmount ca (liabilityAt ca) x
 have sums:=credit_once ca (liabilityAt ca) x
 unfold creditSchedule
 split
 · simp [SpecialUses];grind
 · have correct:SpecialUses ca x q:=by
    refine ⟨by grind,by grind,by grind,?_,?_,?_,?_,?_,?_,by unfold q;omega⟩
    all_goals cases ca <;> simp only [q,creditAmount,Bool.false_eq_true,↓reduceIte]<;>try exact Nat.min_comm ..
   change some q=some v ↔ _
   constructor
   · intro h; rw [←Option.some.inj h];exact correct
   · intro t
     generalize q=w at correct ⊢
     cases v;cases w
     dsimp only [SpecialUses] at correct t
     rcases t with ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,hs⟩
     rcases correct with ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,ho⟩
     congr 2
     omega
end TaxLaw.BarrierLaw
