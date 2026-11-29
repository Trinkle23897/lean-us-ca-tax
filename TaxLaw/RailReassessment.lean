import TaxLaw.RailDates
namespace TaxLaw.Railcars
open SourceReading Procedure Merchants Lean
def escapeAllowed (fraudOrWillful : Bool) (y : Nat) (assessment : Date)
 (notification : Option Date) :=
 let limit : Date := ⟨y+4,8,1⟩
 assessment.valid && notification.any (fun (d : Date) => d.valid &&
  assessment.stamp≤d.stamp && (fraudOrWillful || d.stamp≤limit.stamp))
theorem fraud_still_needs_notice (y : Nat) (a : Date) : escapeAllowed true y a none = false := by simp [escapeAllowed]
def escapeOffset (refundNotBarred paidErrorSameAudit : Bool) (refund proposed : Nat) :=
 let credit := if refundNotBarred && paidErrorSameAudit then refund else 0
 (proposed-credit,credit-proposed)
theorem escape_net (r p : Nat) :
 let s := escapeOffset true true r p
 s.1 + r = s.2 + p ∧ (s.1 = 0 ∨ s.2=0) := by dsimp [escapeOffset];omega
def penaltyAssessmentPercent (validBasis willfulOrFraud negligent : Bool) :=
 if !validBasis then 0 else if willfulOrFraud then 25 else if negligent then 10 else 0
def propertyReturn (levied danger unlawful installmentCompliant allowsLevy facilitates bestInterests : Bool) :=
 levied && !danger && (unlawful || installmentCompliant && !allowsLevy || facilitates || bestInterests)
def allowablePetition (served filed : Date) (securityAtFiling : Bool) :=
 served.valid && filed.valid && securityAtFiling && served.stamp≤filed.stamp && filed.stamp≤(addDays 10 served).stamp
def installment_11253 : Article "CA:11253" :=
  ⟨onFacts (fun q : Date × ExciseSecurity.Installment =>
    let (taxBillDue,x) := q
    ExciseSecurity.arrangement 11341 true {x with noticeFinal:=taxBillDue})⟩
def returnProperty_11254 : Article "CA:11254" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (levied,danger,unlawful,current,securedLevy,collect,best) := q
    propertyReturn levied danger unlawful current securedLevy collect best)⟩
def estimate_11311 : Article "CA:11311" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (neglectedOrRefused,year,availableEstimate) := q
    if neglectedOrRefused then some (year,availableEstimate) else none)⟩
def service_11312 : Article "CA:11312" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (writtenEstimateAndAssessment,personal,mailed1013RecordAddress) := q
    writtenEstimateAndAssessment && (personal || mailed1013RecordAddress))⟩
def redetermine_11314 : Article "CA:11314" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (dissatisfied,reportOrOtherAvailableData) := q
    dissatisfied && reportOrOtherAvailableData)⟩
def escape_11315 : Article "CA:11315" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (entireEscape,underassessmentByMisreport,discovered) := q
    discovered && (entireEscape || underassessmentByMisreport))⟩
def valuePercent_11316 : Article "CA:11316" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (under11311_14_15,willfulOrFraud,negligent) := q
    penaltyAssessmentPercent under11311_14_15 willfulOrFraud negligent)⟩
def priorYear_11317 : Article "CA:11317" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool × Bool × Nat × Nat =>
    let (escapedYear,rollYear,originalRate,unbarred,paidSameAudit,withInterest,debtWithAdditions) := q
    (escapedYear != rollYear,originalRate,if rollYear≥1981 && escapedYear<1981 then 4 else 1,escapeOffset unbarred paidSameAudit withInterest debtWithAdditions))⟩
def effective_11318 : Article "CA:11318" :=
  ⟨onFacts (fun q : Bool × Nat × Date × Option Date =>
    let (wrongfulIntent,year,assessed,validNoticeOrBillReceived) := q
    escapeAllowed wrongfulIntent year assessed validNoticeOrBillReceived)⟩
def interestPeriod_11319 : Article "CA:11319" :=
  ⟨onFacts (fun q : Nat × Date × Date × Bool × Bool =>
    let (year,paid,entered,boardError,otherThanValuationOpinion) := q
    let start : Date := ⟨year,12,10⟩
    if paid.stamp>start.stamp && !(boardError && otherThanValuationOpinion) then some (start,entered) else none)⟩
def immediate_11351 : Article "CA:11351" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Option Date × Bool =>
    let (afterLien,delayJeopardy,service,filed,secured) := q
    if afterLien && delayJeopardy then some (service,if filed.any (fun d => allowablePetition service d secured) then none else some (addDays 10 service)) else none)⟩
def emergencyNotice_11352 : Article "CA:11352" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (jeopardyLabel,notice11312,notice11404,explainsImmediateDueAndTenDays) := q
    jeopardyLabel && notice11312 && notice11404 && explainsImmediateDueAndTenDays)⟩
def security_11353 : Article "CA:11353" :=
  ⟨onFacts (fun q : Date × Date × Bool =>
    let (served,filed,deposited) := q
    allowablePetition served filed deposited)⟩
def late_11354 : Article "CA:11354" :=
  ⟨onFacts (fun q : Bool × Nat × Date × Date =>
    let (finalUnpaid,taxCents,due,paid) := q
    if finalUnpaid then some (rounded taxCents 10,due,paid) else none)⟩
def disaster_11407 : Article "CA:11407" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (foundDisaster,care,willful,perjuryStatement,basis) := q
    foundDisaster && care && !willful && perjuryStatement && [11319,11405,11430].contains basis)⟩
def innocent_11408_5 : Article "CA:11408.5" :=
  ⟨ExciseAssessment.spouses_30285.rule⟩
def error_11409 : Article "CA:11409" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool × Bool × Bool × Nat =>
    let (periodStart,officialUnreasonableErrorOrDelay,contributes,timelyReport,taxpayerSignificantCause,declaration,interest) := q
    if periodStart.year≥2000 && officialUnreasonableErrorOrDelay && contributes && timelyReport && !taxpayerSignificantCause && declaration then interest else 0)⟩
def books_11652 : Article "CA:11652" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (taxable,boardRequires) := q
    taxable && boardRequires)⟩
def railRecords_11653 : Article "CA:11653" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (caLines,necessaryRecords,demanded) := q
    (caLines && necessaryRecords,caLines && demanded))⟩
def request_11654 : Article "CA:11654" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (possessesOrControlsCA,boardRequests) := q
    possessesOrControlsCA && boardRequests)⟩
def disclosure_11655 : Article "CA:11655" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (authorisedInState,recipientTaxOfficial,interstate,reciprocal,writtenAgreementAndRequest,taxUseAndConfidentiality) := q
    (authorisedInState,recipientTaxOfficial && interstate && reciprocal && writtenAgreementAndRequest && taxUseAndConfidentiality))⟩
def privacy_11656 : Article "CA:11656" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (coveredPreparer,knowingOrReckless,otherPurposeUse,discloses,consent,compulsoryExcepted,otherLaw) := q
    if !otherLaw && coveredPreparer && knowingOrReckless && (otherPurposeUse || discloses && !(consent || compulsoryExcepted)) then some (1000,12) else none)⟩
def generalFund_11701 : Article "CA:11701" :=
  ⟨CivicProperty.institution "Transmit all money received under the part to the State Treasurer for the General Fund."⟩
def refund_11702 : Article "CA:11702" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (warrant,necessary,deposited) := q
    if warrant then min necessary deposited else 0)⟩
end TaxLaw.Railcars
