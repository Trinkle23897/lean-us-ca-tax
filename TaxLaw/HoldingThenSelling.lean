import TaxLaw.BuyoutOfPartner
namespace TaxLaw.PropertyPartnerLaw
open Lean
open FirmPartner (Deposit Contribution Sale Gain)
open California (Date)
/-- Cash admission in an earlier year, including share of outstanding
   debt. Proportionate cash distribution and entire interest sale in 2025,
   no §751(b) exchanges. All ordinary K-1 basis changes are pre-2025.
   One uniform holding period. -/
structure LocalBook where
 priorBasisChange : Int
 serviceClaimZeroBasis : Nat
 testedInventory : Inventory
 netFromTestedAsset : Int
 deriving Repr,FromJson,ToJson
structure Selling where
 paidIn : Nat
 stableLiabilityShare : Nat
 acquired : Date
 distribution : Date
 cashDistribution : Nat
 transfer : Date
 proceedsExcludingDebt : Nat
 sellingExpenses : Nat
 us : LocalBook
 ca : LocalBook
 wages : Nat
 /-- Single, full-year resident, no other owners' items for 2025.
     Valid uniform holding period, no §751(b), SE, net QBI,
     recapture, collections, NIIT, AMT or other preferences. -/
 supportedSingleResident : Bool
 deriving Repr,ToJson,FromJson

def start (x : Selling) : Deposit :=
 ⟨x.paidIn,0,0,false,⟨0,x.stableLiabilityShare,0,0⟩,true⟩
def preExit (x : Selling) (r : LocalBook) :=
 ((FirmPartner.invest (start x)).outsideCost:Int)+r.priorBasisChange
def current (x : Selling) (r : LocalBook) : Allocation :=
 ⟨(preExit x r).toNat,x.cashDistribution,[],[],false,true⟩
def soldClaim (r : LocalBook) : Claim := ⟨.transfer,.services,r.serviceClaimZeroBasis,0⟩
def offer (ca : Bool) (x : Selling) (l : LocalBook) (basis : Nat) (goods : Bool) : Sale :=
 ⟨x.proceedsExcludingDebt,x.stableLiabilityShare,x.sellingExpenses,basis,
  ⟨claim ca (soldClaim l),0,0,if goods then l.netFromTestedAsset else 0⟩⟩
def longSale (x : Selling) := decide (x.transfer.stamp > (ISO.afterMonths x.acquired 12).stamp)
def longDistribution (x : Selling) := decide (x.distribution.stamp > (ISO.afterMonths x.acquired 12).stamp)
def datesWork (x : Selling) :=
 x.supportedSingleResident && x.acquired.valid && x.acquired.year<2025 &&
 x.distribution.valid2025 && x.transfer.valid2025 && x.distribution.stamp<x.transfer.stamp &&
 (ISO.afterMonths x.acquired 12).valid && x.wages≥60000 && x.sellingExpenses≤x.proceedsExcludingDebt
structure SellerBook where
 opening : Nat
 inventory : Bool
 paidOut : Bases
 sale : Gain
 allCapital : Int
 longCapital : Int
 deriving Repr,DecidableEq,ToJson
def sellingBook (ca : Bool) (x : Selling) (l : LocalBook) (b : Bool) (d : Bases) :=
 let s := gain ca (offer ca x l d.interestLeft b)
 let long := (if longSale x then s.capital else 0) + (if longDistribution x then (d.partnerGain:Int) else 0)
 SellerBook.mk (preExit x l).toNat b d s (s.capital + d.partnerGain) long
def book (ca : Bool) (x : Selling) (l : LocalBook) : Option SellerBook := do
 if preExit x l<0 then none else
   let i ← classify ca l.testedInventory
   let d ← payAssets (current x l)
   some (sellingBook ca x l i d)

theorem valid_book (ca : Bool) (x : Selling) (l : LocalBook) (v : SellerBook) :
 book ca x l = some v ↔ preExit x l≥0 ∧ classify ca l.testedInventory=some v.inventory ∧
    payAssets (current x l)=some v.paidOut ∧ v=sellingBook ca x l v.inventory v.paidOut := by
 by_cases h:preExit x l<0
 · simp [book,h];omega
 have g:preExit x l≥0:=by omega
 simp only [book,h,g,↓reduceIte,true_and,Bind.bind,Option.bind_eq_some_iff,Option.some.injEq]
 constructor
 · rintro ⟨i,hi,d,hd,rfl⟩;exact ⟨hi,hd,rfl⟩
 · rintro ⟨a,b,c⟩;exact ⟨_,a,_,b,c.symm⟩

/-- No debt is subtracted twice. The identity holds even if the
    earlier cash distribution already exhausted outside basis. -/
theorem one_gain (ca : Bool) (x : Selling) (l : LocalBook) (v : SellerBook)
    (h : book ca x l=some v) :
    v.sale.ordinary+v.allCapital+x.paidIn+l.priorBasisChange+x.sellingExpenses =
        (x.cashDistribution:Int)+x.proceedsExcludingDebt := by
 obtain ⟨h1,_,h3,h4⟩:=(valid_book ..).mp h
 have a:=(balanced ..).mp h3
 have f:(current x l).basisBefore + v.paidOut.partnerGain =
       x.cashDistribution + v.paidOut.interestLeft := by
   have m:=a.2.2.2.2.2.2.2.1
   have n:=a.2.2.2.2.2.2.2.2.2
   simp [current,hotDue,coldDue,total] at m n ⊢
   omega
 have b:preExit x l = (x.paidIn:Int)+x.stableLiabilityShare+l.priorBasisChange := by
   simp [preExit,start,FirmPartner.invest,FirmPartner.movement,FirmPartner.contributedBasis,
      FirmPartner.inside,FirmPartner.recognizedAtEntry];omega
 simp only [current] at f
 let s:=offer ca x l v.paidOut.interestLeft v.inventory
 have k:=(split_price ca s _).mp rfl
 have k1:=k.1
 have k2:=k.2.2
 have link : v.sale.ordinary+v.allCapital =
     (gain ca s).ordinary+(gain ca s).capital+v.paidOut.partnerGain := by
   have u:=congrArg (fun r:SellerBook=>r.sale.ordinary+r.allCapital) h4
   change _=(gain ca s).ordinary+((gain ca s).capital+(v.paidOut.partnerGain:Int)) at u
   exact u.trans (Int.add_assoc ..).symm
 change _ + x.sellingExpenses = (x.proceedsExcludingDebt:Int)+x.stableLiabilityShare at k1
 change _ + _ + (v.paidOut.interestLeft:Int)=_ at k2
 omega
end TaxLaw.PropertyPartnerLaw
