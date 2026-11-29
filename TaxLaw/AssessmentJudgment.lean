import TaxLaw.UnsecuredRemedies
namespace TaxLaw.UnsecuredBooks
open SourceReading Procedure Merchants Lean
def renewal (previous : Date) (next : Date) :=
 if next.valid && withinMonths previous 120 next && next.stamp≥previous.stamp then next else previous
def judgmentCharge (costs premiums replacement : Nat) := costs+premiums+replacement
def feeOnRelease (recorded cancellation paid : Bool) (fee : Nat) :=
 if !recorded then none else if cancellation then some 0 else if paid then some fee else none
structure Judgment where
 recorded : Date
 reRecorded : List Date
 asOf : Date
 releasedOrOtherwiseDischarged : Bool
 formerTaxCanceled : Bool
 paidFully : Bool
 recordedSatisfaction : Bool
 ordinaryFee : Nat
 propertyInCountyDuringLien : Bool
 personalProperty : Bool
 valuePurchaserWithoutActualKnowledge : Bool
 ordinaryUnstayedPeriodConfirmed : Bool
 deriving Repr,ToJson,FromJson
structure LienView where
 tenYearPoint : Date
 withinUnreleasedPeriod : Bool
 validAgainstParty : Bool
 satisfactionFeeOption : Option Nat
 deriving Repr,ToJson,DecidableEq
def protectedGoods (j : Judgment) :=
 j.personalProperty && j.valuePurchaserWithoutActualKnowledge
def recordedJudgment (j : Judgment) : Except String LienView := do
 if !j.recorded.valid || !j.asOf.valid || !j.ordinaryUnstayedPeriodConfirmed then
  throw "请核对登记日、展期及法定例外"
 let mut latest := j.recorded
 for day in j.reRecorded do
   if day.stamp≤latest.stamp || day.stamp≥(months latest 120).stamp ||
      day.stamp>j.asOf.stamp || !day.valid then throw "只处理有效期内连续登记的展期"
   latest := day
 let last := months latest 120
 if j.asOf.stamp==last.stamp then throw "十周年当日须核对确切起讫时间"
 let f := feeOnRelease j.recordedSatisfaction j.formerTaxCanceled j.paidFully j.ordinaryFee
 let standing := !j.releasedOrOtherwiseDischarged && f.isNone &&
          j.asOf.stamp≥latest.stamp && j.asOf.stamp<last.stamp
 return ⟨last,standing,standing && j.propertyInCountyDuringLien && !protectedGoods j,f⟩
theorem authorized_cancellation_no_fee (paid : Bool) (n : Nat) :
 feeOnRelease true true paid n = some 0 := rfl
def receded (movable : Bool) : Judgment :=
 ⟨⟨2012,5,3⟩,[⟨2022,4,30⟩],⟨2025,3,9⟩,false,false,false,false,17,true,movable,true,true⟩
def certifyDelinquency : Article "CA:3101" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (unpaidThroughFollowingMonth,registeredProperNotice,completeCertificate,daysToCertificateAndFiling) := q
    unpaidThroughFollowingMonth && registeredProperNotice && completeCertificate && daysToCertificateAndFiling≥10)⟩
def amount : Article "CA:3102" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (filed,tax,penalty,interest) := q
    if filed then some (tax+penalty+interest) else none)⟩
def recordedEffect : Article "CA:3103" :=
  ⟨onFacts recordedJudgment⟩
def substituteForInterest : Article "CA:3104" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (additionalPenalty,_interest) := q
    additionalPenalty)⟩
def enforcementCharge : Article "CA:3104.5" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (costs,postedPremium,otherwiseApplicable) := q
    judgmentCharge costs postedPremium otherwiseApplicable)⟩
def renew : Article "CA:3105" :=
  ⟨onFacts (fun q : Date × Date =>
    let (since,rerecorded) := q
    months (renewal since rerecorded) 120)⟩
def execution : Article "CA:3106" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (judgment,collectorRequested,ordinaryRequirements) := q
    judgment && collectorRequested && ordinaryRequirements)⟩
def satisfaction : Article "CA:3107" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (recorded,legallyCanceled,paid,fee) := q
    feeOnRelease recorded legallyCanceled paid fee)⟩
def postponedSale : Article "CA:3201" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (controllerDirectionCoveredDwelling,allSecured) := q
    if controllerDirectionCoveredDwelling then some allSecured else none)⟩
def warrantEquivalent : Article "CA:3202" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (noticeRecordedThere,directedToSheriffOrMarshal) := q
    noticeRecordedThere && directedToSheriffOrMarshal)⟩
def advance : Article "CA:3203" :=
  ⟨onFacts (fun q : Nat × Nat × Bool =>
    let (ordinaryWritCosts,publication,dgsApproved) := q
    ordinaryWritCosts + if dgsApproved then publication else 0)⟩
def feesToLien : Article "CA:3204" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (prior,issuance,recording,enforcement) := q
    prior+issuance+recording+enforcement)⟩
def vesselNotice : Article "CA:3205" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × Bool =>
    let (properWritten,daysFromDelinquency,dmvNotified,paid) := q
    let chosen := properWritten && daysFromDelinquency≤30
    (chosen,chosen && dmvNotified && paid))⟩
end TaxLaw.UnsecuredBooks
