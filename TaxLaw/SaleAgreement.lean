import TaxLaw.SaleSteps
namespace TaxLaw.DefaultSale
open SourceReading Procedure Merchants Lean
def heldUntil (ruleThree : Bool) (start : Date) :=
 months start (if ruleThree then 36 else 60)
def publicSaleType (short : Bool) (start sale : Date) : Bool := (heldUntil short start).stamp≤sale.stamp
def multiParty (short : Bool) (start sale : Date) : Bool := (heldUntil short start).stamp<sale.stamp
theorem at_anniversary (short : Bool) (start : Date) :
 publicSaleType short start (heldUntil short start) = true ∧
 multiParty short start (heldUntil short start)=false := by simp [publicSaleType,multiParty]
def minimumAgreement (defaultAmount redemptionCharge costs postponement : Nat)
 (priorUnsoldAuction : Bool) (approvedAlternative : Option Nat) :=
 let minimum := defaultAmount+redemptionCharge+costs+postponement
 if priorUnsoldAuction then approvedAlternative.getD minimum else minimum
structure Approval where
 decision : Date
 approves : Bool
 hearingProperlyNoticedAndHeld : Bool
 statutoryFindingOnSubstantialEvidence : Bool
 price : Nat
 typicalTaxSaleValue : Nat
 toRedeem4102 : Nat
 deriving Repr,ToJson,FromJson
def oneFinding (x : Approval) :=
 x.price≥x.typicalTaxSaleValue || x.typicalTaxSaleValue<x.toRedeem4102
def boardApplies (x : Approval) :=
 x.approves && (x.decision.year<2026 ||
  (x.hearingProperlyNoticedAndHeld && x.statutoryFindingOnSubstantialEvidence && oneFinding x))
theorem too_low_even_if_approved (x : Approval) (y : x.decision.year≥2026)
 (h : x.price<x.typicalTaxSaleValue) (k : x.toRedeem4102≤x.typicalTaxSaleValue) :
 boardApplies x=false := by
 simp [boardApplies,oneFinding,show ¬ x.decision.year<2026 by omega,
   show ¬ x.price≥x.typicalTaxSaleValue by omega,show ¬ x.typicalTaxSaleValue<x.toRedeem4102 by omega]
def courtDay (x : Approval) :=
 if x.decision.year≥2026 then some (California.Statute.plusDays 45 x.decision) else none
def earliest (published : Date) : Moment :=
 ⟨California.Statute.plusDays 21 published,1021⟩
structure Agreement where
 approval : Approval
 controllerSignedAndAuthorized : Bool
 registeredMail : Date
 allWaivedOrAcknowledged : Bool
 firstPublication : Date
 effective : Moment
 singleUnterminatedParcelPaidAt : Option Moment
 noPriceOrPaidPerTerms : Bool
 eligiblePartiesOtherNoticesConsiderationAndDatesConfirmed : Bool
 deriving Repr,ToJson,FromJson
structure AgreementResult where
 boardRequirementsMet : Bool
 firstPossible : Moment
 nominalCourtChallenge : Option Date
 effectiveAsScheduled : Bool
 voidToExtentRedeemed : Bool
 executeDeedFree : Bool
 deriving Repr,ToJson,DecidableEq
def agreement (a : Agreement) : Except String AgreementResult := do
 let y := a.approval.decision.year
 if !a.eligiblePartiesOtherNoticesConsiderationAndDatesConfirmed || ![2025,2026].contains y ||
   !a.approval.decision.valid || !a.registeredMail.valid || !a.firstPublication.valid ||
   !a.effective.day.valid || a.effective.minute≥1440 || a.effective.day.year != y ||
   a.firstPublication.stamp<a.approval.decision.stamp ||
   (!a.allWaivedOrAcknowledged && a.registeredMail.stamp<a.approval.decision.stamp) ||
   a.singleUnterminatedParcelPaidAt.any (fun t => !t.day.valid || t.minute≥1440) then
   throw "Check authority, required findings, eligible parties and dates."
 let board := boardApplies a.approval
 let allowed := board && a.controllerSignedAndAuthorized &&
   a.effective.value≥(earliest a.firstPublication).value &&
     (a.allWaivedOrAcknowledged || noticeWindow 45 60 a.registeredMail a.effective.day)
 let redeemed := allowed && beforeAuction a.effective a.singleUnterminatedParcelPaidAt
 return ⟨board,earliest a.firstPublication,courtDay a.approval,allowed && !redeemed,
         redeemed,allowed && !redeemed && a.noPriceOrPaidPerTerms⟩
def agreementTax : Article "CA:3771" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (tax,assessment) := q
    tax || assessment)⟩
def trustee : Article "CA:3772" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (treasurerActingAsTrustee,consent) := q
    (treasurerActingAsTrustee,treasurerActingAsTrustee && consent))⟩
def publicInterest : Article "CA:3772.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (part2Corporation,dwellingServeOrRehab,vacantServeBuildOrPublic,hsc50093,repairsOf179203ToStandard) := q
    (part2Corporation && (dwellingServeOrRehab || vacantServeBuildOrPublic),hsc50093,repairsOf179203ToStandard))⟩
def equivalent : Article "CA:3773" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (power,cityAgencyOrDistrictCountyCollects) := q
    power && cityAgencyOrDistrictCountyCollects)⟩
def stateRight : Article "CA:3774" :=
  ⟨CivicProperty.institution "State has the same Chapter 8 rights as an agency to which the property was deeded for taxes."⟩
def statePrice : Article "CA:3775" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (stateOrCounty,jointBoardControllerAndAnyCity,paymentCollector) := q
    !stateOrCounty || (jointBoardControllerAndAnyCity && paymentCollector))⟩
def noSale : Article "CA:3776" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (activeCertificate,buyerTaxingAgency,depositedFund,required4527) := q
    activeCertificate && buyerTaxingAgency && depositedFund<required4527)⟩
def priorAgency : Article "CA:3791" :=
  ⟨onFacts (fun q : Bool × Date × Date × Bool × Bool × Bool =>
    let (shorter,declared,sale,soldTwoYearsOrDeededToNonstateAgency,partlySold,rightSurvives) := q
    (publicSaleType shorter declared sale && soldTwoYearsOrDeededToNonstateAgency,partlySold && rightSurvives))⟩
def otherPublic : Article "CA:3791.3" :=
  ⟨onFacts (fun q : Bool × Date × Date × Bool × Bool =>
    let (shorter,declared,sale,stateCountyOrCollectedDistrict,redevelopmentInSurvey) := q
    publicSaleType shorter declared sale && (stateCountyOrCollectedDistrict || redevelopmentInSurvey))⟩
def nonprofit : Article "CA:3791.4" :=
  ⟨onFacts (fun q : Bool × Date × Date × Bool × Bool × Bool × Bool =>
    let (lien,declared,sale,specifiedNonprofit,residentialOrVacantToPermittedEnd,boardApproved,termsInDeed) := q
    publicSaleType lien declared sale && specifiedNonprofit && residentialOrVacantToPermittedEnd && boardApproved && termsInDeed)⟩
def rentPayment : Article "CA:3791.5" :=
  ⟨onFacts (fun q : Bool × Option Nat =>
    let (publicOwnedRentLeaseOrContract,agreementAmount) := q
    if publicOwnedRentLeaseOrContract then agreementAmount else none)⟩
def joint : Article "CA:3792" :=
  ⟨onFacts (fun q : Bool × Date × Date × Nat × Bool =>
    let (shorter,declared,sale,agencies,soldTwoYearsOrDeeded) := q
    multiParty shorter declared sale && agencies≥2 && soldTwoYearsOrDeeded)⟩
def partsAllowed : Article "CA:3793" :=
  ⟨onFacts (fun agreementUnderArticle : Bool => (agreementUnderArticle,agreementUnderArticle))⟩
def offerPrice : Article "CA:3793.1" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Bool × Option Nat × Bool × Bool =>
    let (amounts,throughSale,selling,netLoan,failed,approved,nonprofit,permittedInstallments) := q
    (minimumAgreement amounts throughSale selling netLoan failed approved,nonprofit && permittedInstallments))⟩
def maxOption : Article "CA:3794" :=
  ⟨onFacts (fun start : Date => months start 36)⟩
def boardPrice : Article "CA:3794.3" :=
  ⟨onFacts (fun x : Approval => (boardApplies x,courtDay x))⟩
def controller : Article "CA:3795" :=
  ⟨onFacts (fun granted : Bool => if granted then "sign, retain copy and send original to collector" else "return reasons to parties and allow revision")⟩
def conditions : Article "CA:3795.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (nonprofit,localPlan,articlesStatePurpose,rehabilitationReasonableMaximumBenefit) := q
    !nonprofit || (localPlan && articlesStatePurpose && rehabilitationReasonableMaximumBenefit))⟩
def authorizeWritten : Article "CA:3796" :=
  ⟨onFacts (fun writtenControllerDirective : Bool => writtenControllerDirective)⟩
def details : Article "CA:3797" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (parcelAndName,agreementTypeParties,boardCopy,rightsIfActive,effectiveMoment,claimAndExcessNotice) := q
    parcelAndName && agreementTypeParties && boardCopy && rightsIfActive && effectiveMoment && claimAndExcessNotice)⟩
def publishAgreement : Article "CA:3798" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (paper,weeklyThree,threePosted) := q
    if paper then weeklyThree else threePosted)⟩
def publicationLoss : Article "CA:3798.1" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (cost,estimatedAuction) := q
    estimatedAuction<cost)⟩
def sendAgreement : Article "CA:3799" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Date =>
    let (ackOrWaiver,searchedRegistered,day,effective) := q
    ackOrWaiver || (searchedRegistered && noticeWindow 45 60 day effective))⟩
def costToAgency : Article "CA:3800" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (purchasingTaxAgencyOrNonprofit,cost) := q
    if purchasingTaxAgencyOrNonprofit then cost else 0)⟩
def fileCopy : Article "CA:3801" :=
  ⟨CivicProperty.institution "File affidavit of prescribed notice of agreement with county tax collector."⟩
def effectiveFloor : Article "CA:3802" :=
  ⟨onFacts earliest⟩
def paidBefore : Article "CA:3803" :=
  ⟨onFacts agreement⟩
def noCharge : Article "CA:3804" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (unredeemed,noPrice,properPayment) := q
    if unredeemed && (noPrice || properPayment) then some 0 else none)⟩
def fixRequired : Article "CA:3804.2" :=
  ⟨onFacts (fun clericalOrFactError : Bool => if clericalOrFactError then some (0,true) else none)⟩
def deedConditions : Article "CA:3805" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (usual,powerLevyAndLien,buyerName,allNecessaryConditions) := q
    usual && powerLevyAndLien && buyerName && allNecessaryConditions)⟩
def sameConveyance : Article "CA:3806" :=
  ⟨onFacts (fun q : Bool × Burden =>
    let (fraud,encumbrance) := q
    (!fraud,survives encumbrance))⟩
def trustFund : Article "CA:3808" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (lieu37915,payment) := q
    if lieu37915 then (payment,0) else (0,payment))⟩
def commence : Article "CA:3809" :=
  ⟨onFacts (fun q : Date × Date =>
    let (execution,filed) := q
    withinYear execution filed)⟩
def crossProceed : Article "CA:3810" :=
  ⟨onFacts (fun q : Date × Date =>
    let (execution,commenced) := q
    withinYear execution commenced)⟩
def reportOnDeed : Article "CA:3811" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (controllerAssessorAuditor,nameBothDatesPriceDescription) := q
    controllerAssessorAuditor && nameBothDatesPriceDescription)⟩
def saleMargin : Article "CA:3813" :=
  ⟨onFacts (fun sale : Date => ("sale entered on current and delinquent roll",sale))⟩
def coagency : Article "CA:3841" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (deededForTaxesCount,sellerAndBuyerAmongThem,agreed) := q
    deededForTaxesCount≥2 && sellerAndBuyerAmongThem && agreed)⟩
end TaxLaw.DefaultSale
