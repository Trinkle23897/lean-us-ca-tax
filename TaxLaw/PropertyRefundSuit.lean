import TaxLaw.PropertyRecovery
namespace TaxLaw.ParcelRefund
open SourceReading Procedure Merchants Lean
inductive Rejection where
 | ordinary (refused : Date)
 | noActionMailed
 | applicationWasClaim (delinquency decision : Date)
 deriving Repr,ToJson,FromJson
def considered : Rejection → Option Date
 | .ordinary d => some d
 | .noActionMailed => none
 | .applicationWasClaim d finalDay => some (OwnerRedemption.laterDate d finalDay)
def actionTime (claim suit : Date) (t : Rejection) : Bool :=
 match considered t with
 | none => suit.stamp>(months claim 6).stamp
 | some d => suit.stamp≥d.stamp && suit.stamp≤(months d 6).stamp
def minimumSecurity (withCharges fullValue : Nat) := withCharges-2*fullValue/3
theorem security_minimal (owed full collateral : Nat) :
 minimumSecurity owed full≤collateral ↔ 3*owed≤2*full+3*collateral := by
 unfold minimumSecurity
 omega
inductive PaidProof where
 | full
 | plan4216 (ownerFirstClaimWithinRules paidFirstWithinSix : Bool)
    (remainingWithCharges latestFullValue pledged : Nat) (defaulted : Bool)
 | escape48375 (ownerFirstFiledFromJuly1997 upheld503 defaulted : Bool)
 | none
 deriving Repr,ToJson,FromJson
def authorized : PaidProof → Bool
 | .full => true
 | .plan4216 b timely owing full amount failed =>
    b && timely && minimumSecurity owing full≤amount && !failed
 | .escape48375 plan penalty failed => plan && !penalty && !failed
 | .none => false
def exhaust (timelyClaim prosecuted nonValueAccepted : Bool) :=
 timelyClaim && (prosecuted || nonValueAccepted)
theorem stipulation_never_replaces_claim (a b : Bool) : exhaust false a b=false := rfl
def survives (commenced : Date) (allServiceAndReturn : Option Date) (stipulation general : Bool) :=
 stipulation || general || allServiceAndReturn.any (DefaultSale.withinYear commenced)
structure Suit where
 earlierClaim : Date
 status : Rejection
 commenced : Date
 authorizedPersonProperDefendantSuperiorNotSmallClaims : Bool
 timelyClaimOnSameGroundAndPortion : Bool
 exhaustionOtherwiseMet : Bool
 nonValuationStipulationAccepted : Bool
 payments : PaidProof
 asOf : Date
 summonsServiceAndReturn : Option Date
 timelyUnderWrittenExtension : Bool
 nonExcludedGeneralAppearance : Bool
 no5148OtherBarsAndDatesVerified : Bool
 deriving Repr,ToJson,FromJson
structure ProcedureStatus where
 deemedRejection : Option Date
 nominalCommenceBy : Option Date
 requiredBondOrPledge : Nat
 filingTestsMet : Bool
 missedService : Bool
 deriving Repr,ToJson,DecidableEq
def refundAction (x : Suit) : Except String ProcedureStatus := do
 let date := considered x.status
 if !x.no5148OtherBarsAndDatesVerified || !x.earlierClaim.valid || !x.commenced.valid || !x.asOf.valid ||
   x.earlierClaim.stamp>x.commenced.stamp || x.commenced.stamp>x.asOf.stamp ||
   date.any (fun d => !d.valid || d.stamp<x.earlierClaim.stamp) ||
   x.summonsServiceAndReturn.any (fun k => !k.valid || k.stamp<x.commenced.stamp || k.stamp>x.asOf.stamp) then
     throw "Review chronology, procedural grounds and all deadlines."
 let amount := match x.payments with
   | .plan4216 _ _ d v _ _ => minimumSecurity d v
   | _ => 0
 let received := exhaust x.timelyClaimOnSameGroundAndPortion x.exhaustionOtherwiseMet
      x.nonValuationStipulationAccepted
 let filing := x.authorizedPersonProperDefendantSuperiorNotSmallClaims && received &&
      actionTime x.earlierClaim x.commenced x.status && authorized x.payments
 let missed := x.asOf.stamp>(months x.commenced 12).stamp &&
   !survives x.commenced x.summonsServiceAndReturn x.timelyUnderWrittenExtension x.nonExcludedGeneralAppearance
 return ⟨date,date.map (months · 6),amount,filing,missed⟩
def superiorOnly : Article "CA:5140" :=
  ⟨onFacts refundAction⟩
def limitation : Article "CA:5141" :=
  ⟨onFacts (fun q : Date × Date × Rejection =>
    let (claim,filed,denied) := q
    actionTime claim filed denied)⟩
def administrative : Article "CA:5142" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (timely,prosecuted,accepted,allGrounds) := q
    exhaust timely prosecuted accepted && allGrounds)⟩
def partOnly : Article "CA:5143" :=
  ⟨onFacts (fun q : List Nat × List Nat =>
    let (sued,challenged) := q
    sued.all (fun part => challenged.contains part))⟩
def judgment : Article "CA:5144" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (invalid,taxOnInvalidPart) := q
    if invalid then taxOnInvalidPart else 0)⟩
def security : Article "CA:5145" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat × Bool × Bool × Nat × Nat =>
    let (ownerFirstTimely,validFirst,owing,value,bond,defaulted,lost,hypothetical,interestPaid) := q
    (authorized (.plan4216 ownerFirstTimely validFirst owing value bond defaulted),if lost then hypothetical-interestPaid else 0))⟩
def escapeSecurity : Article "CA:5145.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat × Nat =>
    let (ownerFirstAndWrittenSince199707,upheld503,defaulted,noRecovery,wouldEarn,paid506) := q
    (authorized (.escape48375 ownerFirstAndWrittenSince199707 upheld503 defaulted),if noRecovery then wouldEarn-paid506 else 0))⟩
def againstCounty : Article "CA:5146" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (collectedForCity,summons,cityNotified) := q
    if collectedForCity then some (California.Statute.plusDays 30 summons,California.Statute.plusDays 30 cityNotified,false) else none)⟩
def summons : Article "CA:5147" :=
  ⟨onFacts (fun q : Date × Option Date × Bool × Bool × Bool =>
    let (suit,servedWithReturn,extended,generalAppearance,excludedMotionOnly) := q
    survives suit servedWithReturn extended (generalAppearance && !excludedMotionOnly))⟩
def stateAssessed : Article "CA:5148" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Date × Date =>
    let (singleAssesseeSuit,namesBoardAndCounties,servedBoardAlone,properVenue,disclosedGrounds,timelyDesignatedPetition,paidAfterward,lastMail,filed) := q
    singleAssesseeSuit && namesBoardAndCounties && servedBoardAlone && properVenue && disclosedGrounds && timelyDesignatedPetition && paidAfterward && lastMail.stamp≤filed.stamp && filed.stamp≤(months lastMail 48).stamp)⟩
def precedence : Article "CA:5149" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (non5148,otherSpecialPriority) := q
    non5148 && !otherSpecialPriority)⟩
def lateBase : Article "CA:5149.5" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (afterDelinquency,allowedTax) := q
    if afterDelinquency then some allowedTax else none)⟩
def neutralVenue : Article "CA:5161" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (publicPlaintiff,eitherJurisdiction,presidingEither) := q
    !publicPlaintiff || !(eitherJurisdiction || presidingEither))⟩
def evidence : Article "CA:5170" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (stateAssessmentRefund,valuationEvidence) := q
    stateAssessmentRefund && valuationEvidence)⟩
def pledge (cents : Nat) : Suit :=
 ⟨⟨2024,9,5⟩,.ordinary ⟨2025,1,9⟩,⟨2025,7,9⟩,true,true,false,true,
   .plan4216 true true 700000 900000 cents false,⟨2025,10,17⟩,none,false,false,true⟩
def noWritten (amount : Nat) : Request :=
 {caseRefund with verifiedWrittenProperClaim:=none,eligibleRefundCents:=amount}
def specialNotice (explicitSix : Bool) : Request :=
 let filed := California.Date.mk 2025 1 15
 {caseRefund with local5105Adopted:=false,route:=if explicitSix then .advisedAppeal filed else .unadvisedAppeal filed}
end TaxLaw.ParcelRefund
