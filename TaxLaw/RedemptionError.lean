import TaxLaw.RedemptionPlan
namespace TaxLaw.OwnerRedemption
open SourceReading Procedure Merchants Lean
-- AB 1416 permits a plan application in place of an existing plan only
-- beginning January 1, 2026. September cutoff is independently verified.
structure Disaster where
 request : Date
 verifiedFollowingSeptember : Date
 eligibleEmergencyCounty : Bool
 existingPlan : Bool
 applicationAlreadySubmitted : Bool
 substantial194DamageInCountyAccepted : Bool
 otherDisasterRelief : Bool
 collectorGranted : Bool
 assessedInterestCents : Nat
 deriving Repr,ToJson,FromJson
def permitsDelay (x : Disaster) :=
 x.request.stamp≤x.verifiedFollowingSeptember.stamp && x.eligibleEmergencyCounty &&
   (x.existingPlan || (x.applicationAlreadySubmitted && x.request.year≥2026)) &&
   x.substantial194DamageInCountyAccepted && !x.otherDisasterRelief
theorem must_exist_2025 (x : Disaster) (y : x.request.year=2025)
 (h : permitsDelay x = true) : x.existingPlan = true := by
 simp [permitsDelay,y] at h
 grind
structure Delay where
 discretionary : Bool
 deferredYears : Nat
 interestAtMaturity : Nat
 deriving Repr,ToJson,DecidableEq
def disaster (x : Disaster) : Except String Delay := do
 if !x.request.valid || ![2025,2026].contains x.request.year ||
    !x.verifiedFollowingSeptember.valid || x.verifiedFollowingSeptember.month != 9 ||
     x.verifiedFollowingSeptember.day != 1 ||
     (x.collectorGranted && !permitsDelay x) ||
     (x.assessedInterestCents>0 && !x.collectorGranted) then
   throw "Verify relief, applicable cutoff, and collector action."
 return ⟨permitsDelay x,if x.collectorGranted then 1 else 0,x.assessedInterestCents⟩
structure ErrorClaim where
 recordsShowCollectorErrorUnderpayWithCertificate : Bool
 shortfallCents : Nat
 paid : Date
 proper4114NoticeMailed : Option Date
 asOf : Date
 deficiencyPaid : Bool
 bonaFidePurchaseOrEncumbranceBeforeTransfer : Bool
 orderedWithWrittenLegalConsent : Bool
 unextendedDatesVerified : Bool
 deriving Repr,ToJson,FromJson
inductive Remedy where
 | noticeNeeded | paid | mayCollect | secured | unsecuredAgainstOriginal | barred | canceled
 deriving Repr,ToJson,DecidableEq
def remedy (d : ErrorClaim) : Remedy :=
 if d.deficiencyPaid then .paid else
 let cutoff := (months d.paid 48).stamp
 if let some posted := d.proper4114NoticeMailed.filter (fun t => t.stamp≤cutoff) then
   if civilDay d.asOf ≤ civilDay posted + 30 then .mayCollect else
     if d.bonaFidePurchaseOrEncumbranceBeforeTransfer then .unsecuredAgainstOriginal else .secured
 else if d.asOf.stamp≤cutoff then .noticeNeeded else
   if d.orderedWithWrittenLegalConsent then .canceled else .barred
theorem buyer_protection (d : ErrorClaim) (h : d.bonaFidePurchaseOrEncumbranceBeforeTransfer) :
 remedy d ≠ .secured := by unfold remedy; simp [h]; split <;> grind
structure Defect where
 route : Remedy
 nominalLastMail : Date
 demandedOnTransfer : Nat
 lienOnTransfer : Bool
 deriving Repr,ToJson,DecidableEq
def correction (d : ErrorClaim) : Except String Defect := do
 if !d.unextendedDatesVerified || !d.paid.valid || !d.asOf.valid || d.paid.stamp>d.asOf.stamp ||
    !d.recordsShowCollectorErrorUnderpayWithCertificate || d.shortfallCents=0 ||
    d.proper4114NoticeMailed.any (fun t => !t.valid || t.stamp<d.paid.stamp || t.stamp>d.asOf.stamp) then
   throw "Verify shortfall, dates and proper service on original assessee."
 let r := remedy d
 let secured := r==.secured
 return ⟨r,months d.paid 48,if secured || r==.unsecuredAgainstOriginal then d.shortfallCents else 0,secured⟩
def relief : Article "CA:4222.5" :=
  ⟨onFacts disaster⟩
def additional : Article "CA:4101.5" :=
  ⟨onFacts (fun inDefault : Bool => (inDefault,false))⟩
def twoAlternatives : Article "CA:4104" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (offRoll,publicNontaxAcquisition,originalTaxPenalty,assessorBasedIncludingCosts) := q
    if offRoll && !publicNontaxAcquisition then some (originalTaxPenalty,assessorBasedIncludingCosts) else none)⟩
def chargeCollector : Article "CA:4104.3" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (settled2630,unpaidAll) := q
    if settled2630 then some (true,unpaidAll) else none)⟩
def collector : Article "CA:4105" :=
  ⟨CivicProperty.institution "County tax collector receives redemption applications as redemption officer."⟩
def estimate : Article "CA:4105.1" :=
  ⟨CivicProperty.institution "Tax collector prepares redemption amount estimate."⟩
def issueRedemption : Article "CA:4105.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (redeemed,requested,electronic) := q
    (redeemed && requested,redeemed && electronic))⟩
def copies : Article "CA:4106" :=
  ⟨onFacts (fun assessorOrAuditorRequested : Bool => if assessorOrAuditorRequested then 3 else 2)⟩
def receipt : Article "CA:4106.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (approvedProcedure,mail,requested) := q
    if approvedProcedure && mail then some (requested,0,true) else none)⟩
def dispose : Article "CA:4107" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (order,certified26205,retainedMonths,elapsedMonths) := q
    (order && certified26205 && retainedMonths≥144,elapsedMonths≥144))⟩
def fileUnderOath : Article "CA:4108" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Nat × Bool × Nat =>
    let (monthsSince,auditorDates,swornSameDay,monthsAfterClose,swornItemized,reduction) := q
    (monthsSince≤12 && auditorDates && swornSameDay && monthsAfterClose≤6 && swornItemized,reduction))⟩
def auditMandate : Article "CA:4108.5" :=
  ⟨onFacts (fun asOf : Date => if asOf.stamp≥19930701 && asOf.stamp<19940701 then none else some 36)⟩
def rollMargin : Article "CA:4109" :=
  ⟨onFacts (fun q : Date × Option (String × Nat × Nat) =>
    let (day,part) := q
    (day,part))⟩
def supplementalRecord : Article "CA:4109.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (installments,payerPropertyAmountYearsCertificate) := q
    (installments,!installments || payerPropertyAmountYearsCertificate))⟩
def indexDefault : Article "CA:4110" :=
  ⟨CivicProperty.institution "Maintain current index or workable system showing unpaid positions of defaulted property."⟩
def quietTitle : Article "CA:4113" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (redeemed,claimsThroughOrRedeemer) := q
    redeemed && claimsThroughOrRedeemer)⟩
def properNotice : Article "CA:4114" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Date × Date =>
    let (errorBalanceAndTransferWarning,registeredOrCertified,originalAssesseeLastAddress,original,mailed) := q
    errorBalanceAndTransferWarning && registeredOrCertified && originalAssesseeLastAddress && mailed.stamp≥original.stamp && mailed.stamp≤(months original 48).stamp)⟩
def routeTransfer : Article "CA:4115" :=
  ⟨onFacts correction⟩
def tooLate : Article "CA:4116" :=
  ⟨onFacts (fun d : ErrorClaim => (remedy d==.barred || remedy d==.canceled,remedy d==.canceled))⟩
end TaxLaw.OwnerRedemption
