import TaxLaw.PropertyRefundSuit
namespace TaxLaw.RollRepair
open SourceReading Procedure Merchants Lean
inductive Reason where
 | ordinary (auditDone : Option Date)
 | unreported441 (periodVerified : Date)
 | soleOmittedDeclineForRealOrCoveredHome
 | veteran2055
 | assessorValueJudgmentOtherwise
 | stateRoll (nonjudgment4876OrAudit48765 : Bool) (waiverThrough : Option Date)
 deriving Repr,ToJson,FromJson
def lastDay (day : Date) : Reason → Option Date
 | .ordinary t => some (ParcelRefund.extendDay (months day 48) (t.map (months · 6)))
 | .unreported441 last => some last
 | .soleOmittedDeclineForRealOrCoveredHome => some (months day 12)
 | .veteran2055 => some (months day 96)
 | .assessorValueJudgmentOtherwise => none
 | .stateRoll eligible waiver => if eligible then some (ParcelRefund.extendDay (months day 48) waiver) else none
def timely (assessed now : Date) (reason : Reason) :=
 assessed.stamp≤now.stamp && (lastDay assessed reason).any (fun d => now.stamp≤d.stamp)
theorem judgment_requires_separate_basis (a b : Date) :
 timely a b .assessorValueJudgmentOtherwise=false := by simp [timely,lastDay]
def historicTax (increase ratioPPM ratePPM : Nat) :=
 let tax := increase*ratioPPM*ratePPM
 if tax%1000000000000=0 then some (tax/1000000000000) else none
def noNewLien (wasSecured protectedBuyerOrBurden : Bool) := wasSecured && protectedBuyerOrBurden
structure Increased where
 reason : Reason
 assessedOn : Date
 correctedOn : Date
 mistakenlyOmittedValueCents : Nat
 ratioYearOfErrorPPM : Nat
 rateYearOfErrorPPM : Nat
 originalSecured : Bool
 interveningBonaFideTransferOrEncumbrance : Bool
 ordinaryLocalCorrectionNoticesDatesAndRatioVerified : Bool
 deriving Repr,ToJson,FromJson
structure Increase where
 nominalLast : Option Date
 withinListedGround : Bool
 taxIncrease : Nat
 protection48365 : Bool
 unsecuredAgainstOriginal : Bool
 deriving Repr,ToJson,DecidableEq
def corrected (a : Increased) : Except String Increase := do
 let limit := lastDay a.assessedOn a.reason
 let valid := match a.reason with
   | .ordinary x => !x.any (fun d => !d.valid || d.stamp>a.correctedOn.stamp || d.stamp<a.assessedOn.stamp)
   | .stateRoll .. | .soleOmittedDeclineForRealOrCoveredHome => false
   | _ => true
 if !valid || !a.ordinaryLocalCorrectionNoticesDatesAndRatioVerified || !a.assessedOn.valid ||
   !a.correctedOn.valid || a.correctedOn.year != 2025 || a.assessedOn.stamp>a.correctedOn.stamp ||
   limit.any (fun d => !d.valid) then throw "Review legal reason, dates and notices."
 if !timely a.assessedOn a.correctedOn a.reason then return ⟨limit,false,0,false,false⟩
 let some n := historicTax a.mistakenlyOmittedValueCents a.ratioYearOfErrorPPM a.rateYearOfErrorPPM
   | throw "Review fractional amounts and each applicable annual rate."
 let shield := noNewLien a.originalSecured a.interveningBonaFideTransferOrEncumbrance
 return ⟨limit,true,n,shield,shield || !a.originalSecured⟩
def declaratory (locally recentDirectAndProperParties : Bool) (change overdue filed : Date) :=
 locally && recentDirectAndProperParties && DefaultSale.withinYear change filed &&
   civilDay filed≤civilDay overdue+30
def includeAssessment : Article "CA:4801" :=
  ⟨onFacts (fun sameMannerAndTime : Bool => sameMannerAndTime)⟩
def legalAdviser : Article "CA:4802" :=
  ⟨onFacts (fun civilAdviserToSupervisors : Bool => civilAdviserToSupervisors)⟩
def delegate : Article "CA:4804" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (constitutional,resolutionEligibleOfficer,enumeratedProceduresAndRecording,requestedAndWaived) := q
    let can := !constitutional && resolutionEligibleOfficer && enumeratedProceduresAndRecording
    (can,can && requestedAndWaived))⟩
def budgetBar : Article "CA:4806" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (levy,voluntaryEvenUnderProtest,rateBudgetClaim,publiclyApplied) := q
    levy.year<1939 && voluntaryEvenUnderProtest && rateBudgetClaim && publiclyApplied)⟩
def cannotEnjoin : Article "CA:4807" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (coveredPropertyCollection,bankruptcy) := q
    (coveredPropertyCollection,bankruptcy))⟩
def declarationOnly : Article "CA:4808" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Date × Date =>
    let (localTax,allegedChangeAndProperParties,effective,late,filed) := q
    (declaratory localTax allegedChangeAndProperParties effective late filed,false))⟩
def mistake : Article "CA:4831" :=
  ⟨onFacts (fun q : Reason × Date × Date =>
    let (reason,assessed,repair) := q
    timely assessed repair reason)⟩
def disabledVeteran : Article "CA:4831.1" :=
  ⟨onFacts (fun q : Date × Date =>
    let (assessed,repair) := q
    timely assessed repair .veteran2055)⟩
def ownerClerical : Article "CA:4831.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (auditedNonTaxOrSubstantiallyHigh,afterDelivery,within532Terms,certified) := q
    auditedNonTaxOrSubstantiallyHigh && afterDelivery && within532Terms && certified)⟩
def controllerDeadline : Article "CA:4832" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (auditorClerical,reportOrSummarySent) := q
    auditorClerical && !reportOrSummarySent)⟩
def smallClerical : Article "CA:4832.1" :=
  ⟨onFacts (fun q : Bool × Nat × Bool =>
    let (auditorError,shortage,choseCancel) := q
    auditorError && shortage≤500 && choseCancel)⟩
def appealRelief : Article "CA:4833.1" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (authorizedPending16461,original,finalTax,paidWithin60) := q
    if authorizedPending16461 then some (original-finalTax,decide (5*paidWithin60≥4*finalTax)) else none)⟩
def correctionOfficer : Article "CA:4834" :=
  ⟨CivicProperty.institution "County auditor makes authorized corrections."⟩
def clericalDelinquent : Article "CA:4834.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (defect,disposed) := q
    defect && !disposed)⟩
def consentNecessary : Article "CA:4835" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (unpaidBefore,unpaidAfter) := q
    decide (unpaidAfter<unpaidBefore))⟩
def decrease : Article "CA:4836" :=
  ⟨onFacts (fun q : Bool × Option Date × Bool × Date × Bool =>
    let (entitled,noticeDate,processed,claim,unpaidIncrease) := q
    (entitled && (processed || noticeDate.isSome),noticeDate.any (fun d => DefaultSale.noticeWindow 0 60 d claim),unpaidIncrease))⟩
def historical : Article "CA:4836.5" :=
  ⟨onFacts corrected⟩
def dateAndChange : Article "CA:4837" :=
  ⟨onFacts (fun q : Date × String =>
    let (date,kind) := q
    (date,kind))⟩
def recreate : Article "CA:4838" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (calamityReconstructed,beforeDeclaration,certifiedToAll,postedOnRoll) := q
    calamityReconstructed && beforeDeclaration && certifiedToAll && postedOnRoll)⟩
def erroneousAgain : Article "CA:4839.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (redeclared,boardOrder) := q
    redeclared && boardOrder)⟩
def notLegallySecured : Article "CA:4840" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (satisfactoryVerifiedWritten,sufficientReal,stateAssessed) := q
    if satisfactoryVerifiedWritten then some (sufficientReal || stateAssessed,sufficientReal) else none)⟩
def publishAgain : Article "CA:4841" :=
  ⟨onFacts (fun errorCarried : Bool => if errorCarried then ["republication","supplement"] else [])⟩
def correctNotice : Article "CA:4842" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool =>
    let (discoveredLate,withinSixty,duration,adverseMaterialEffect) := q
    discoveredLate && withinSixty && duration≥7 && !adverseMaterialEffect)⟩
def stateClerical : Article "CA:4876" :=
  ⟨onFacts (fun q : Bool × Date × Date × Option Date =>
    let (recordsEstablishNonjudgment,day,atTime,limit) := q
    timely day atTime (.stateRoll recordsEstablishNonjudgment limit))⟩
def stateAudit : Article "CA:4876.5" :=
  ⟨onFacts (fun q : Bool × Date × Date × Option Date =>
    let (auditedIncorrectTangibleOrHigh,day,atTime,limit) := q
    timely day atTime (.stateRoll auditedIncorrectTangibleOrHigh limit))⟩
def hearIncrease : Article "CA:4877" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (increased,hearingOpportunity,noticeDays) := q
    !increased || (hearingOpportunity && noticeDays≥5))⟩
def boardRecord : Article "CA:4878" :=
  ⟨onFacts (fun q : Date × String =>
    let (day,nature) := q
    (day,nature))⟩
def notifyAuditor : Article "CA:4879" :=
  ⟨onFacts (fun situsCountyOrCity : String => ("assessment correction to auditor",situsCountyOrCity))⟩
def preserve : Article "CA:4880" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (oppositeEntry,filedPublicStatement) := q
    oppositeEntry && filedPublicStatement)⟩
end TaxLaw.RollRepair
