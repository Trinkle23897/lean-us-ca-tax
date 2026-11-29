import TaxLaw.GoingIntoDefault
namespace TaxLaw.DefaultSale
open SourceReading Procedure Merchants Lean
def noticeToParty (searched identified mailAndDetails : Bool) (sent proposed : Date) :=
 searched && (!identified || (mailAndDetails && noticeWindow 45 120 sent proposed))
theorem reasonable_unfound (mailed : Bool) (sent proposed : Date) :
 noticeToParty true false mailed sent proposed = true := by simp [noticeToParty]
def noticeToHome (primary effort informed writingAttempt : Bool)
  (personalDay writtenDay sale : Date) :=
 !primary || (effort && noticeWindow 10 120 personalDay sale &&
    (informed || (writingAttempt && civilDay writtenDay+5≤civilDay sale)))
def defenseDate (deed : Date) (refusal : Option Date) :=
 months (OwnerRedemption.laterDate deed (refusal.getD deed)) 12
def withinYear (since actionDate : Date) :=
 since.stamp≤actionDate.stamp && actionDate.stamp≤(months since 12).stamp
def mayChallenge (deed : Date) (petition refused : Option Date) (filed : Date) :=
 petition.any (fun p => withinYear deed p &&
    refused.any (fun r => p.stamp≤r.stamp && withinYear r filed))
theorem must_petition (deed filed : Date) (refused : Option Date) :
 mayChallenge deed none refused filed = false := rfl
structure Rescission where
 recordedAndShouldNotHaveSold : Bool
 soldToBonaFideBuyer : Bool
 encumberedForValueAfterRecord : Bool
 counselWriting : Bool
 purchaserWriting : Bool
 boardHearingWithRequiredInfo : Bool
 certifiedRequestedReceiptLastAddress : Bool
 daysBeforeHearing : Nat
 boardExercisedExecutedAcknowledgedRecorded : Bool
 originalPrice : Nat
 poolInterestFromPurchase : Nat
 modernSaleFactsDatesVerified : Bool
 deriving Repr,ToJson,FromJson
def byHearing (s : Rescission) :=
 s.boardHearingWithRequiredInfo && s.certifiedRequestedReceiptLastAddress && s.daysBeforeHearing≥45
structure Undo where
 boardMay : Bool
 needsHearing : Bool
 deedVoidAndDefaultRestored : Bool
 refundAfterRecord : Nat
 deriving Repr,ToJson,DecidableEq
def boardUndo (s : Rescission) : Except String Undo := do
 if !s.modernSaleFactsDatesVerified || s.soldToBonaFideBuyer || s.encumberedForValueAfterRecord then
    throw "Protected interests or historic sale need separate review."
 let allowed := s.recordedAndShouldNotHaveSold && s.counselWriting &&
                   (s.purchaserWriting || byHearing s)
 let final := s.boardExercisedExecutedAcknowledgedRecorded
 if final && !allowed then throw "Missing prerequisites for rescission."
 return ⟨allowed,!s.purchaserWriting,final,if final then s.originalPrice+s.poolInterestFromPurchase else 0⟩
def onOrder (redemption spent enhancement : Nat) (goodFaithPossessionFaciallyRegular : Bool) :=
 (spent+(if goodFaithPossessionFaciallyRegular then enhancement else 0),redemption-spent)
def recoverCounty (price spent : Nat) := price-spent
theorem no_second_repayment (price spent : Nat) (h : spent ≤ price) :
 recoverCounty price spent + spent = price := by unfold recoverCounty; omega
def partiesNotice : Article "CA:3701" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Date × Date × Bool =>
    let (reasonable,identified,allInfoCertifiedReturn,day,auction,bankruptcy) := q
    (noticeToParty reasonable identified allInfoCertifiedReturn day auction,bankruptcy))⟩
def noticeInPaper : Article "CA:3702" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Date × Date =>
    let (seatAndDistrict,sharedOr3381,requiredExistingAndMissingByThreePosts,weeklyThree,started,sale) := q
    (seatAndDistrict || sharedOr3381 || requiredExistingAndMissingByThreePosts) && weeklyThree && civilDay started+21≤civilDay sale)⟩
def avoidExpense : Article "CA:3703" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (boardEstimatedAuction,publicationCost) := q
    boardEstimatedAuction<publicationCost)⟩
def intended : Article "CA:3704" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (timePlace,electronic,addressStationsAndInstructions,parcelAssesseeMinimum,cutoffAndExcessRights,postSaleIfUnsold,depositIfRequired,creditRevivalIfOffered) := q
    timePlace && (!electronic || addressStationsAndInstructions) && parcelAssesseeMinimum && cutoffAndExcessRights && postSaleIfUnsold && depositIfRequired && creditRevivalIfOffered)⟩
def advertise : Article "CA:3704.5" :=
  ⟨onFacts (fun authorizedByBoardAndAdditional : Bool => authorizedByBoardAndAdditional)⟩
def reachOccupant : Article "CA:3704.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Date × Date × Date × Nat =>
    let (exemption,addressMatch,vacantRequired,effort,informed,fallback,visit,written,sale,allowedCost) := q
    (noticeToHome (exemption || addressMatch || vacantRequired) effort informed fallback visit written sale,allowedCost,false))⟩
def publicBidder : Article "CA:3705" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (cityOrState,taxingOrRevenue) := q
    cityOrState || taxingOrRevenue)⟩
def assessorReport : Article "CA:3716" :=
  ⟨onFacts (fun q : Date × Bool × Date =>
    let (sale,buyerNameDatePriceAndDescription,delivered) := q
    noticeWindow 0 30 sale delivered && buyerNameDatePriceAndDescription)⟩
def reportSale : Article "CA:3718" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (depositedLikeCollections,finalToTreasurerAndAuditorCopy,adCostsParcelSumsRollIdsRecording) := q
    depositedLikeCollections && finalToTreasurerAndAuditorCopy && adCostsParcelSumsRollIdsRecording)⟩
def trust : Article "CA:3719" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (receipts,ad,recording) := q
    (ad,receipts-ad-recording))⟩
def agencyClaim : Article "CA:3720" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (nonRevenueExceptStateCounty,consentAndEntitlement,noticeCopySent) := q
    if nonRevenueExceptStateCounty && consentAndEntitlement then some (California.Statute.plusDays 60 noticeCopySent) else none)⟩
def claimBasis : Article "CA:3721" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (eligibleNotRevenue,precedingTaxOrAssessment,detailsUnpaidAndRates) := q
    eligibleNotRevenue && precedingTaxOrAssessment && detailsUnpaidAndRates)⟩
def giveBoard : Article "CA:3722" :=
  ⟨onFacts (fun q : Bool × List Nat =>
    let (timeExpired,received) := q
    if timeExpired then some received else none)⟩
def stayShare : Article "CA:3723" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (disputed,settled,inTrust) := q
    if disputed && !settled then inTrust else 0)⟩
def orderShares : Article "CA:3724" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (correctOrSettled,agencyRevenueCountyCollects) := q
    (correctOrSettled && !agencyRevenueCountyCollects,correctOrSettled && agencyRevenueCountyCollects,correctOrSettled))⟩
def fileSuit : Article "CA:3725" :=
  ⟨onFacts (fun q : Date × Date × Option Date × Option Date × Date =>
    let (saleCompleted,deed,petition,refused,filed) := q
    if saleCompleted.year≥2012 then some (mayChallenge deed petition refused filed) else none)⟩
def defend : Article "CA:3726" :=
  ⟨onFacts (fun q : Date × Option Date =>
    let (deed,refusal) := q
    defenseDate deed refusal)⟩
def quietBuyer : Article "CA:3727" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (purchasedAtTaxSale,buyerOrClaimingThrough) := q
    purchasedAtTaxSale && buyerOrClaimingThrough)⟩
def decree : Article "CA:3728" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat × Bool × Bool =>
    let (order,redemption,expended,improvementGain,qualified,paidAsOrdered) := q
    (months order 6,onOrder redemption expended improvementGain qualified,paidAsOrdered))⟩
def newDeed : Article "CA:3728.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (unpaidSixMonths,executionDeliveryShown,judgmentFinal) := q
    (unpaidSixMonths,unpaidSixMonths && executionDeliveryShown,unpaidSixMonths && executionDeliveryShown && judgmentFinal))⟩
def courtReturn : Article "CA:3729" :=
  ⟨onFacts (fun q : Bool × Date × Date × Nat × Nat =>
    let (voidAndPurchaser,finalJudgment,claim,price,alreadyCovered) := q
    if voidAndPurchaser && withinYear finalJudgment claim then some (recoverCounty price alreadyCovered) else none)⟩
def boardRescission : Article "CA:3731" :=
  ⟨onFacts boardUndo⟩
def delegate : Article "CA:3731.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (countyOfficer,resolution,mandatoryBoardHearing) := q
    countyOfficer && resolution && !mandatoryBoardHearing)⟩
end TaxLaw.DefaultSale
