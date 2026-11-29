import TaxLaw.PriorBusinessWindows
namespace TaxLaw.CarryLaw
open Lean
open Loss
-- §25108(a),(b),(c). Do not offset one member's California
-- income with another member's unused California losses.
structure Member where
 governedBy25101or25101_15 : Bool
 apportionedNetHere : Int
 allocatedNonbusinessHere : Int
 carryAfterOtherLimitations : Nat
 electsWatersEdgeThisYear : Bool
 attributableToOtherwiseExcludedMembers : Nat
 deriving Repr,ToJson,FromJson
structure MemberLoss where
 originThisYear : Nat
 deniedWatersEdge : Nat
 claimedHere : Nat
 subjectHere : Nat
 deriving Repr,DecidableEq,ToJson
def forMember (x : Member) : Option MemberLoss :=
 if !x.governedBy25101or25101_15 then none else
 let (base,orig):=statePosition x.apportionedNetHere x.allocatedNonbusinessHere
 let stop:=if x.electsWatersEdgeThisYear
     then min x.carryAfterOtherLimitations x.attributableToOtherwiseExcludedMembers else 0
 let take:=min base (x.carryAfterOtherLimitations-stop)
 some ⟨orig,stop,take,base-take⟩
def LocalLoss (x : Member) (m : MemberLoss) :=
 let amount:=x.apportionedNetHere+x.allocatedNonbusinessHere
 x.governedBy25101or25101_15 ∧ m.originThisYear=(-amount).toNat ∧
 (x.electsWatersEdgeThisYear → m.deniedWatersEdge=min x.carryAfterOtherLimitations x.attributableToOtherwiseExcludedMembers) ∧
 (¬x.electsWatersEdgeThisYear → m.deniedWatersEdge=0) ∧
 m.claimedHere=min amount.toNat (x.carryAfterOtherLimitations-m.deniedWatersEdge) ∧
 m.subjectHere+m.claimedHere=amount.toNat
theorem state_loss_position (x : Member) (v : MemberLoss) :
 forMember x=some v ↔ LocalLoss x v := by
 cases v
 simp only [forMember,statePosition,LocalLoss]
 grind
theorem no_new_loss_from_carry (x : Member) (v : MemberLoss) (h : forMember x=some v) :
 (v.originThisYear>0 → v.claimedHere=0) ∧
 ((v.subjectHere+v.claimedHere:Int)-v.originThisYear=x.apportionedNetHere+x.allocatedNonbusinessHere) ∧
 v.claimedHere+v.deniedWatersEdge≤x.carryAfterOtherLimitations := by
 have j:=(state_loss_position _ _).mp h
 obtain ⟨_,f,yes,no,amt,remaining⟩:=j
 by_cases e:x.electsWatersEdgeThisYear=true
 · specialize yes e;omega
 · specialize no e;omega
def affiliated (edge : Bool) : Member := ⟨true,-20000,150000,110000,edge,30000⟩
end TaxLaw.CarryLaw
