import TaxLaw.AllocatingStockLoss
namespace TaxLaw.DamageLaw
open Lean
open Markets
-- Single homogeneous common-stock lot. Newly issued to the
-- individual or partnership. No tacking or change of character
-- other than §1244, no independent AMT or NIIT basis.
structure Subscriber where
 personalBefore : Personal.Input
 subscriberAllocation : OriginalLoss
 acquisition : California.Date
 actualSale : Option California.Date
 worthlessThisYear : Bool
 stateInitialBasis : Nat
 statePriorOrdinary : Nat
 sameBasisRulesWithinAMTAndNoOtherOverrides : Bool
 deriving Repr,FromJson,ToJson
def heldStock (x : Subscriber) : Disaster.Worthless :=
 ⟨.share,x.worthlessThisYear,false,false,⟨0,0,0,0,0⟩,⟨2025,12,31⟩⟩
def forSubscriber (x : Subscriber) : RealLaw.DurationTest :=
 ⟨x.acquisition,x.actualSale.getD (heldStock x).taxYearLastDay,false,none⟩
def forState (x : Subscriber) :=
 {x.subscriberAllocation with basisAtIssue:=x.stateInitialBasis,priorOrdinary1244:=x.statePriorOrdinary}
def isAdmitted (x : Subscriber) :=
 let b:=x.subscriberAllocation
 x.sameBasisRulesWithinAMTAndNoOtherOverrides && x.acquisition.year>1984 &&
 b.investor.individualNotEstateTrustOrCorporation &&
 (b.joint==(x.personalBefore.base.household.filing==.mfj)) &&
 ((x.actualSale.isNone && x.worthlessThisYear && b.netSale==0) ||
   (x.actualSale.isSome && !x.worthlessThisYear))
def line (long : Bool) (v : SplitLoss) :=
 {categorized long (-(v.otherwiseCapital:Int)) with ordinary:=-(v.tradeFor172:Int)}
structure OwnerStock where
 longCapital : Bool
 federal : SplitLoss
 state : SplitLoss
 owner : Personal.Output
 deriving Repr,ToJson
def subscribe (x : Subscriber) : Except String OwnerStock :=
 match isAdmitted x,assigned x.subscriberAllocation,assigned (forState x),RealLaw.moreThanYear (forSubscriber x) with
 | true,some a,some b,some t=>
    match passive x.personalBefore (dual (line t a) (line t b)) with
    | .error e=>.error e
    | .ok r=>.ok ⟨t,a,b,r⟩
 | _,_,_,_=>.error "Establish sale or total worthlessness of a modern common-stock lot, dates, issuer history, holder, adjusted bases, §1244 limits, consistent §1411 and AMT, and no competing ordinary rule, tacking, loss restriction or new NOL."
def MatchesStock (x : Subscriber) (v : OwnerStock) :=
 isAdmitted x ∧ assigned x.subscriberAllocation=some v.federal ∧ assigned (forState x)=some v.state ∧
 RealLaw.moreThanYear (forSubscriber x)=some v.longCapital ∧
 passive x.personalBefore (dual (line v.longCapital v.federal) (line v.longCapital v.state))=.ok v.owner
theorem result_by_holder (x : Subscriber) (v : OwnerStock) (h : subscribe x=.ok v) :
 MatchesStock x v := by
 unfold subscribe at h
 split at h
 · split at h <;> simp_all [MatchesStock] <;>grind
 · contradiction
theorem loss_date (x : Subscriber) (h : isAdmitted x) :
 x.actualSale=some (forSubscriber x).disposed ∧ Disaster.deemedCapitalSale (heldStock x)=none ∨
 x.actualSale=none ∧ Disaster.deemedCapitalSale (heldStock x)=some (forSubscriber x).disposed := by
 cases z:x.actualSale <;>simp [isAdmitted,forSubscriber,Disaster.deemedCapitalSale,Disaster.security,heldStock,z] at * <;>grind
def subscriber (c : Option Bool) : Subscriber :=
 ⟨pay 130000,stockExample c,⟨2025,1,3⟩,some ⟨2025,10,15⟩,false,60000,0,true⟩
def partnerLoss (after : Bool) : Subscriber :=
 let x:=subscriber (some true)
 {x with
  acquisition:=⟨2024,12,if after then 30 else 31⟩,actualSale:=none,worthlessThisYear:=true,
  subscriberAllocation:={shareInFirm (.throughPartnership true) with
    netSale:=0,ledgers:=⟨[⟨50001,50000,0,100001,100001⟩],(newCompany 30001).unclosedFirstYearUpToLoss,true⟩}}
end TaxLaw.DamageLaw
