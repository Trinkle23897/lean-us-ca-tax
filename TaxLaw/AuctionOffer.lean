import TaxLaw.OwnerAtAuction
namespace TaxLaw.DefaultSale
open SourceReading Procedure Merchants Lean
def backup (whenSale : Date) (sealedEligible defaultedHighest commercialMain : Bool)
  (earlierFailed : Option Date) :=
 defaultedHighest && (sealedEligible || (whenSale.year<2029 &&
     (commercialMain || earlierFailed.any (fun d => (months d 12).stamp<whenSale.stamp))))
theorem no_public_fallback (d : Date) (failed kind : Bool) (earlier : Option Date)
 (h : d.year≥2029) : backup d false failed kind earlier = false := by
 simp [backup,show ¬ d.year<2029 by omega]
def sealedEligible (mineralPartial otherInterest mineralWhole appurtenantOwner unusable
 contiguous requestedCombination dominantOrRightOfWay : Bool) :=
 (mineralPartial && otherInterest) || (mineralWhole && appurtenantOwner) ||
 (unusable && ((contiguous && requestedCombination) || dominantOrRightOfWay))
def objectAgency (bothCertifiedBeforeFirst revenueDistrict executedNoOptionAtMinimum : Bool) :=
 bothCertifiedBeforeFirst && (!revenueDistrict || executedNoOptionAtMinimum)
def blockedByAgency (objected district timelyChapter8AtApprovedOrProRata : Bool) :=
 objected && !district && timelyChapter8AtApprovedOrProRata
structure Offer where
 redemption4102 : Nat
 additionalCosts : Nat
 postponementLoanNet : Nat
 welfareWithValidAppraisal : Option Nat
 previouslyNoAcceptableBid : Bool
 approvedRepeatPriceSameOrNext : Option Nat
 currentOwnerDirectOrIndirect : Bool
 price : Nat
 highestFailed : Bool
 commercialRealty : Bool
 failedPreviousPublic : Option Date
 auction : Date
 boardApprovedScopeCheckedNoOtherAdjustments : Bool
 deriving Repr,ToJson,FromJson
def ordinaryMinimum (o : Offer) := o.redemption4102+o.additionalCosts+o.postponementLoanNet
def welfareMinimum (o : Offer) (fair : Nat) := max (ordinaryMinimum o) ((fair+1)/2)
theorem welfare_minimum (o : Offer) (fair : Nat) :
 welfareMinimum o fair ≥ ordinaryMinimum o ∧ 2*welfareMinimum o fair ≥ fair := by
 unfold welfareMinimum
 omega
def initialBid (o : Offer) := (o.welfareWithValidAppraisal.map (welfareMinimum o)).getD (ordinaryMinimum o)
def ownerMeets (o : Offer) := !o.currentOwnerDirectOrIndirect || o.price≥ordinaryMinimum o
theorem owner_bar (o : Offer) (who : o.currentOwnerDirectOrIndirect)
 (less : o.price<ordinaryMinimum o) : ownerMeets o=false := by simp [ownerMeets,who]; omega
structure SaleFloor where
 firstMinimum : Nat
 now : Nat
 priceAllowed : Bool
 mayOfferRunnerUp : Bool
 creditDepositIfRequired : Nat
 deriving Repr,ToJson,DecidableEq
def priceTest (x : Offer) : Except String SaleFloor := do
 if !x.boardApprovedScopeCheckedNoOtherAdjustments || !x.auction.valid ||
    x.auction.year<2025 || x.auction.year>2029 ||
    x.failedPreviousPublic.any (fun d => !d.valid || d.stamp≥x.auction.stamp) ||
    (x.approvedRepeatPriceSameOrNext.isSome && !x.previouslyNoAcceptableBid) ||
    (x.currentOwnerDirectOrIndirect && x.welfareWithValidAppraisal.isSome) then
   throw "Review public-auction prerequisites, appraisal, any reduction and owner bar."
 let start := initialBid x
 let minimum := x.approvedRepeatPriceSameOrNext.getD start
 return ⟨start,minimum,x.price≥minimum && ownerMeets x,
    backup x.auction false x.highestFailed x.commercialRealty x.failedPreviousPublic,deposit minimum⟩
def attempt : Article "CA:3692" :=
  ⟨onFacts (fun q : Date × Option Date × Date × Date =>
    let (becameSubject,noAdequateBids,sealedOffer,notice3702) := q
    ((noAdequateBids.map (months · 72)).getD (months becameSubject 48),OwnerRedemption.laterDate (California.Statute.plusDays 30 sealedOffer) notice3702))⟩
def closeSale : Article "CA:3692.1" :=
  ⟨onFacts (fun q : Bool × Date × Moment =>
    let (reasonableAccess,start,stopOfferingEndBidsPublished) := q
    if reasonableAccess then some (start,stopOfferingEndBidsPublished) else none)⟩
def electronic : Article "CA:3692.2" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (computerBids,collectorLength) := q
    computerBids && collectorLength)⟩
def asIs : Article "CA:3692.3" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (stateCountyOrOfficialEmployee,propertyCondition,outsideDeviceFailureBlocks) := q
    stateCountyOrOfficialEmployee && (propertyCondition || outsideDeviceFailureBlocks))⟩
def currentSale : Article "CA:3693" :=
  ⟨direct (fun x : Offer => x.auction.year<2029) priceTest⟩
def newSale : Article "CA:3693" :=
  ⟨direct (fun x : Offer => x.auction.year≥2029) priceTest⟩
def necessary : Article "CA:3694" :=
  ⟨onFacts (fun approved : Bool => !approved)⟩
def consent : Article "CA:3695" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (both,district,proposed,buy) := q
    let b := objectAgency both district proposed
    (!b,b,blockedByAgency b district buy))⟩
def includedAgency : Article "CA:3695.3" :=
  ⟨onFacts (fun includedInRequiredRedemptionThen : Bool => includedInRequiredRedemptionThen)⟩
def publicObjection : Article "CA:3695.4" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (stateCityTaxAgencyDistrict,publicNeed,writtenDetails,applicationCh8) := q
    stateCityTaxAgencyDistrict && publicNeed && writtenDetails && applicationCh8)⟩
def stopSale : Article "CA:3695.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (nonprofit,residentialRehabOrLowIncome,vacantSpecifiedUse,timelyObjectionAndApplication,conditions37955) := q
    nonprofit && (residentialRehabOrLowIncome || vacantSpecifiedUse) && timelyObjectionAndApplication && conditions37955)⟩
def supplyBoard : Article "CA:3698" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (intentKind,description,minimum) := q
    intentKind && description && minimum)⟩
def auctionFloor : Article "CA:3698.5" :=
  ⟨direct (fun o : Offer => o.welfareWithValidAppraisal.isNone) priceTest⟩
def welfareFloor : Article "CA:3698.7" :=
  ⟨direct (fun o : Offer => o.welfareWithValidAppraisal.isSome) priceTest⟩
def removeParcel : Article "CA:3698.8" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (counselRecommends,bestInterest) := q
    counselRecommends && bestInterest)⟩
def lateResolution : Article "CA:3699" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (action,approved) := q
    (California.Statute.plusDays 5 action,approved))⟩
def copyPublication : Article "CA:3700" :=
  ⟨onFacts (fun q : Bool × Date × Date × Bool =>
    let (allConsents,agencyCopiesDelivered,first,timelyNonprofitRequest) := q
    (allConsents || civilDay agencyCopiesDelivered+30≤civilDay first,timelyNonprofitRequest))⟩
def stateCopy : Article "CA:3700.5" :=
  ⟨onFacts (fun q : Date × Date × Bool × Bool =>
    let (sent,sale,timePlace,postponementsNotified) := q
    noticeWindow 45 120 sent sale && timePlace && postponementsNotified)⟩
end TaxLaw.DefaultSale
