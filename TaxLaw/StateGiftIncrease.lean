import TaxLaw.EarlierOwner
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
open Disposition (ShareOfGiftTax)
deriving instance Repr,FromJson,ToJson for ShareOfGiftTax
def measured (p : ShareOfGiftTax) :=
 p.giftNetOf2522or2523≤p.taxableGiftsExcluding2521 && (p.taxableGiftsExcluding2521>0 || p.totalPaid==0)
def shareOfTax (p : ShareOfGiftTax) :=
 (p.giftNetOf2522or2523*p.totalPaid,max 1 p.taxableGiftsExcluding2521)
structure GiftAdjustment where
 gift : Date
 enactment1961Verified : Option Date
 disposedBeforeAct : Bool
 correspondingHistoricalRulesUsed : Bool
 donorBasisOnGift : Nat
 marketValueOnGift : Nat
 giftTaxItem : ShareOfGiftTax
 spouseOnlyIfValid2513Split : Option ShareOfGiftTax
 deriving ToJson,FromJson,Repr
def laterGift (p : GiftAdjustment) : Option Bool :=
 if !p.gift.valid || (p.gift.year<1955 && !p.correspondingHistoricalRulesUsed) then none
 -- Stats. 1961 ch. 846 §§40,54. Approved June 21, filed June 23,
 -- immediate operation. Reserve an outcome-sensitive historical case.
 else if p.gift.stamp<19610621 then some false
 else if 19610623≤p.gift.stamp then some true
 else (p.enactment1961Verified.filter fun d=>d.valid && (d.stamp==19610621 || d.stamp==19610623)).map
       (fun d=>decide (p.gift.stamp≥d.stamp))
def bothShares (p : GiftAdjustment) :=
 let (a,b):=shareOfTax p.giftTaxItem
 let (x,y):=(p.spouseOnlyIfValid2513Split.map shareOfTax).getD (0,1)
 (a*y+b*x,b*y)
structure Adjustment where
 adjustment24916Numerator : Nat
 denominator : Nat
 onGiftOtherwiseEnactment : Bool
 correspondingEarlierLaws : Bool
 deriving Repr,ToJson,DecidableEq
def giftTaxBasis (p : GiftAdjustment) : Option (Option Adjustment) := do
 let onGift ← laterGift p
 if p.disposedBeforeAct then if onGift then none else some none
 else if measured p.giftTaxItem && p.spouseOnlyIfValid2513Split.all measured then
   let (n,d):=bothShares p
   some (some ⟨min n ((p.marketValueOnGift-p.donorBasisOnGift)*d),d,onGift,decide (p.gift.year<1955)⟩)
 else none
theorem denominator_valid (p : GiftAdjustment) : (bothShares p).2>0 := by
 cases h:p.spouseOnlyIfValid2513Split <;>simp [bothShares,shareOfTax,h]
 · omega
 · exact Nat.mul_pos (by omega) (by omega)
def IncreasedBasis (p : GiftAdjustment) (v : Option Adjustment) :=
 match v with
 | none=>p.disposedBeforeAct ∧ laterGift p=some false
 | some a=>¬p.disposedBeforeAct ∧ laterGift p=some a.onGiftOtherwiseEnactment ∧
   measured p.giftTaxItem ∧ p.spouseOnlyIfValid2513Split.all measured ∧ a.denominator>0 ∧
   a.denominator=(bothShares p).2 ∧ (a.correspondingEarlierLaws=true ↔ p.gift.year<1955) ∧
   a.adjustment24916Numerator=min ((p.marketValueOnGift-p.donorBasisOnGift)*a.denominator) (bothShares p).1
theorem each_half_then_cap (p : GiftAdjustment) (v : Option Adjustment) :
 giftTaxBasis p=some v ↔ IncreasedBasis p v := by
 have t:=denominator_valid p
 cases v with
 | none=>cases l:laterGift p <;>simp [giftTaxBasis,IncreasedBasis,l] <;>grind
 | some u=>cases u; cases l:laterGift p <;>simp [giftTaxBasis,IncreasedBasis,l] <;>grind
def jointGift : GiftAdjustment :=
 ⟨⟨2025,3,1⟩,none,false,false,550,600,⟨281,800,40⟩,some ⟨281,562,100⟩⟩
end TaxLaw.ReplacementLaw
