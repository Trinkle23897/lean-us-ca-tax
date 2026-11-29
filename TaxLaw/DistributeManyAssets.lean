import TaxLaw.DividingBasis
namespace TaxLaw.PropertyPartnerLaw
open Lean
/-- Cash and multiple nonmarketable properties. The other statutory
    events are resolved first; hot bases include any §732(d) adjustment.
    A loss in liquidation survives only with no residual class. -/
structure Allocation where
 basisBefore : Nat
 money : Nat
 hot : List Asset
 other : List Asset
 liquidated : Bool
 after751And736NoOtherException : Bool
 deriving Repr,FromJson,ToJson

def hotDue (q : Allocation) := min (q.basisBefore-q.money) (total q.hot Asset.cost)
def leftForCold (q : Allocation) := q.basisBefore-q.money-hotDue q
def coldDue (q : Allocation) :=
  if q.liquidated && !q.other.isEmpty then leftForCold q
  else min (leftForCold q) (total q.other Asset.cost)

structure Bases where
 firmRecognizes : Int
 partnerGain : Nat
 partnerLoss : Nat
 interestLeft : Nat
 hotBases : Assignment
 otherBases : Assignment
 deriving DecidableEq,Repr,ToJson

def bookAssets (q : Allocation) (hot cold : Assignment) :=
 let residue := leftForCold q-coldDue q
 Bases.mk 0 (q.money-q.basisBefore) (if q.liquidated then residue else 0)
    (if q.liquidated then 0 else residue) hot cold

def payAssets (q : Allocation) : Option Bases := do
 if !q.after751And736NoOtherException then none
 else
   let hot ← allocated q.hot (hotDue q)
   let cold ← allocated q.other (coldDue q)
   some (bookAssets q hot cold)

def Treatment (q : Allocation) (v : Bases) : Prop :=
 q.after751And736NoOtherException ∧
 allocated q.hot (hotDue q)=some v.hotBases ∧
 allocated q.other (coldDue q)=some v.otherBases ∧
 Assigned v.hotBases q.hot (hotDue q) ∧ Assigned v.otherBases q.other (coldDue q) ∧
 v.firmRecognizes=0 ∧ v.partnerGain=q.money-q.basisBefore ∧
 v.partnerLoss=(if q.liquidated && q.other.isEmpty then q.basisBefore-q.money-hotDue q else 0) ∧
 (q.liquidated → v.interestLeft=0) ∧
 q.basisBefore+v.partnerGain = q.money+hotDue q+coldDue q+v.partnerLoss+v.interestLeft

private theorem total_cold (q : Allocation) :
 coldDue q≤leftForCold q ∧
 (q.other.isEmpty → coldDue q=0) ∧
 (q.liquidated ∧ !q.other.isEmpty → coldDue q=leftForCold q) := by
 cases g:q.other <;> cases h:q.liquidated <;> simp [coldDue,g,h,total] <;> omega

theorem balanced (q : Allocation) (v : Bases) :
 payAssets q=some v ↔ Treatment q v := by
 have h:hotDue q ≤ q.basisBefore-q.money := Nat.min_le_left ..
 have ⟨hc,he,hf⟩:=total_cold q
 cases ok:q.after751And736NoOtherException
 · simp [payAssets,Treatment,ok]
 cases g:allocated q.hot (hotDue q)
 · simp [payAssets,Treatment,ok,g]
 cases l:allocated q.other (coldDue q)
 · simp [payAssets,Treatment,ok,g,l]
 rename_i a b
 have ha:=exact_fraction _ _ _ g
 have hb:=exact_fraction _ _ _ l
 simp only [leftForCold] at hc hf
 rcases v with ⟨f,gg,ll,ii,ah,ab⟩
 cases x:q.liquidated <;> cases y:q.other.isEmpty <;>
    simp [payAssets,Treatment,ok,bookAssets,g,l,leftForCold,x,y] <;> grind

/-- Pub 541, Chin Ho, the choice changes the inventory and
    correspondingly the property basis, without changing the total. -/
def splitInventory (chosen : Bool) : Allocation :=
  ⟨17000,1500,[⟨if chosen then 4000 else 3500,4000⟩],[⟨6000,11500⟩],true,true⟩

def depreciatedPair (basis : Nat) : Allocation :=
  ⟨basis,0,[],[⟨800,200⟩,⟨250,500⟩],true,true⟩

theorem pub_inventory :
   hotDue (splitInventory true) = 4000 ∧ coldDue (splitInventory true) = 11500 ∧
   hotDue (splitInventory false) = 3500 ∧ coldDue (splitInventory false) = 12000 ∧
   (payAssets (depreciatedPair 400)).map Bases.otherBases = some ⟨450,[80000,100000]⟩ := by
 decide +kernel
end TaxLaw.PropertyPartnerLaw
