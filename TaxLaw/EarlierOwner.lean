import TaxLaw.StateChangesOfBasis
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
inductive PreviousBasis where
 | known (adjustedThroughTransfer : Nat)
 | notKnown
 | boardObtained (adjustedThroughTransfer : Nat)
 | impossibleForBoard (valueAtOriginalAcquisition : Option Nat) (adjustmentsThroughGift : Int)
 deriving ToJson,FromJson,Repr
inductive Origin where
 | trustNotGiftBequestOrDevise (grantor : Nat) (recognizedUnderTransferYear : Int)
 | giftFromLastNongiftOwner (evidence : PreviousBasis) (marketAtGift : Nat)
 deriving ToJson,FromJson,Repr
inductive Predecessor where
 | outsidePeriod | boardMustSeekFacts | boardMustFindValueAtAcquisition
 | amounts (forGain forLoss : Nat)
 deriving DecidableEq,ToJson,Repr
def giftFrom (basis : Int) (value : Nat) :=
 if basis<0 then none else some (Predecessor.amounts basis.toNat (min value basis.toNat))
def comeThrough : Origin → Option Predecessor
 | .trustNotGiftBequestOrDevise b g=>giftFrom (b+g) (b+g).toNat
 | .giftFromLastNongiftOwner p f=>
   match p with
   | .known n | .boardObtained n=>giftFrom n f
   | .notKnown=>some .boardMustSeekFacts
   | .impossibleForBoard none _=>some .boardMustFindValueAtAcquisition
   | .impossibleForBoard (some a) b=>giftFrom (a+b) f
def originalHolder (x : Date × Origin) :=
 if !x.1.valid then none else if x.1.year≤1920 then some .outsidePeriod else comeThrough x.2
def Through : Origin → Predecessor → Prop
 | .trustNotGiftBequestOrDevise a b,v=>∃ n:Nat,(n:Int)=a+b ∧ v=.amounts n n
 | .giftFromLastNongiftOwner (.known a) f,v | .giftFromLastNongiftOwner (.boardObtained a) f,v=>
   v=.amounts a (min a f)
 | .giftFromLastNongiftOwner .notKnown _,v=>v=.boardMustSeekFacts
 | .giftFromLastNongiftOwner (.impossibleForBoard none _) _,v=>v=.boardMustFindValueAtAcquisition
 | .giftFromLastNongiftOwner (.impossibleForBoard (some a) b) f,v=>
   ∃ n:Nat,(n:Int)=a+b ∧ v=.amounts n (min n f)
theorem two_bases (b : Int) (m : Nat) (v : Predecessor) :
 giftFrom b m=some v ↔ ∃ n:Nat,(n:Int)=b ∧ v=.amounts n (min n m) := by
 simp [giftFrom,Nat.min_comm]
 constructor
 · intro h;refine ⟨b.toNat,?_,?_⟩ <;>grind
 · rintro ⟨q,rfl,rfl⟩;simp
theorem from_either_source (o : Origin) (v : Predecessor) : comeThrough o=some v ↔ Through o v := by
 cases o with
 | trustNotGiftBequestOrDevise=>simp only [Through,comeThrough,two_bases];grind
 | giftFromLastNongiftOwner p m=>
   cases p
   case impossibleForBoard q _=>
     cases q
     · simp [comeThrough,Through,eq_comm]
     · simp only [comeThrough,Through,two_bases]
   all_goals simp [comeThrough,Through,giftFrom,Nat.min_comm,eq_comm]
theorem earlier_owner (x : Date × Origin) (v : Predecessor) :
 originalHolder x=some v ↔ x.1.valid ∧
   ((x.1.year≥1921 ∧ Through x.2 v) ∨ (x.1.year<1921 ∧ v=.outsidePeriod)) := by
 rw [←from_either_source];simp [originalHolder];grind
end TaxLaw.ReplacementLaw
