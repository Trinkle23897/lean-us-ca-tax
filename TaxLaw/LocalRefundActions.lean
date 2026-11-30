import TaxLaw.RoutesToParcelRefund

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure LocalRefundSuit where
  request : WrittenRefund
  commenced : Date
  dispute721 : Bool
  boardDenied : Option Date
  actionMailed : Option Date
  finalInstallmentDelinquency : Option Date
  sameGround : Bool
  remediesExhausted : Bool
  nonvaluationOnly : Bool
  assessorAndApplicantStipulationFiled : Bool
  boardAccepted : Bool
  deriving Repr, ToJson, FromJson
def deemedParcelDenial (s : LocalRefundSuit) : Option Date :=
  if s.request.expressClaimInReductionApplication then do
    let due ← s.finalInstallmentDelinquency
    let finalDay ← s.request.finalDecision
    guard (due.valid && finalDay.valid)
    return OwnerRedemption.laterDate due finalDay
  else s.boardDenied
def localActionRows (src : String) (s : LocalRefundSuit) : Plan RegionalEffect :=
  let x := s.request
  let express := x.expressClaimInReductionApplication
  let claim := if express then x.appeal1603 else x.writtenOn
  let filed := claim.getD s.commenced
  let denial := deemedParcelDenial s
  let prior := !s.dispute721 && paidByDate s.commenced claim && writtenParcelClaim {x with evaluated := s.commenced}
  let stipulation := s.nonvaluationOnly && s.assessorAndApplicantStipulationFiled && s.boardAccepted
  let exhausted := ParcelRefund.exhaust prior s.remediesExhausted stipulation
  let rejected := denial.any (fun d => d.valid && filed.stamp≤d.stamp && ParcelRefund.actionTime filed s.commenced (.ordinary d))
  let silence := !express && s.actionMailed.all (fun n => n.valid && s.commenced.stamp<n.stamp) &&
    ParcelRefund.actionTime filed s.commenced .noActionMailed
  if src=="5141" then ⟨src,[dueOn (prior && denial.any Date.valid) (Procedure.months (denial.getD filed) 6) ++
    regionalRow (prior && (rejected || silence)) "Action timely.",
    regionalRow (prior && silence) "May treat claim as rejected before action notice is mailed.",
    startsOn (prior && express && denial.isSome) (denial.getD filed)]⟩
  else ⟨src,[parcelTest prior ++ regionalRow exhausted "Timely claim and exhaustion requirements met.",
    regionalRow (!s.sameGround && !s.dispute721) "Recovery on new ground barred.",
    regionalRow s.nonvaluationOnly "May file joint stipulation with amounts under each position where possible. Board decides with or without hearing." ++
      regionalRow stipulation "Application filing and prosecution satisfied. Timely refund claim still required.",
    regionalRow (!stipulation) "Board retains nonvaluation jurisdiction."]⟩
def suitAfterSilence : LocalRefundSuit :=
  ⟨unadvisedRefund,⟨2026,7,19⟩,false,none,none,none,true,false,true,true,true⟩
structure InstallmentRefundAction where
  owner : Bool
  redemption4216 : Bool
  escape4837_5 : Bool
  initiatedInWriting : Date
  delinquency : Date
  paidFirst : Date
  firstClaimRejected : Date
  commenced : Date
  balanceWithChargesWhenFiled : Nat
  lastEqualizedFullValue : Nat
  pledgedToCollector : Nat
  laterLiabilitiesFullValuesAndPledges : List (Nat × Nat × Nat)
  defaultedAnyObligation : Bool
  penalty503AddedAndUpheld : Bool
  failedToRecover : Bool
  interestPaidOnPlanOr506 : Nat
  hypotheticalImpoundEarnings : Nat
  deriving Repr, ToJson, FromJson
def installmentActionRows (src : String) (s : InstallmentRefundAction) : Plan RegionalEffect :=
  let plan := src=="5145"
  let timing := paidByDate s.firstClaimRejected (some s.paidFirst) &&
    withinProgram s.firstClaimRejected (Procedure.months s.firstClaimRejected 6) s.commenced
  let first := withinProgram s.delinquency (Procedure.months s.delinquency 6) s.paidFirst
  let modern := paidByDate s.paidFirst (some s.initiatedInWriting) && s.initiatedInWriting.stamp≥19970701
  let payment := if plan then ParcelRefund.PaidProof.plan4216 s.redemption4216 first
      s.balanceWithChargesWhenFiled s.lastEqualizedFullValue s.pledgedToCollector false
    else .escape48375 (s.escape4837_5 && modern) s.penalty503AddedAndUpheld false
  let filed := timing && s.owner && ParcelRefund.authorized payment
  let can := filed && !s.defaultedAnyObligation
  let additional := filed && s.failedToRecover
  let loss := regionalRow additional (if plan then "Impound earnings on equal delinquency-date payments less redemption interest."
      else "Impound earnings on tax paid before delinquency less §506 interest.") ++
    regionalAmount additional (s.hypotheticalImpoundEarnings-s.interestPaidOnPlanOr506)
  let security := ParcelRefund.minimumSecurity s.balanceWithChargesWhenFiled s.lastEqualizedFullValue
  let requirements := s.laterLiabilitiesFullValuesAndPledges.map fun (liability,v,pledge) => (ParcelRefund.minimumSecurity liability v,pledge)
  let firstRow := dueOn s.firstClaimRejected.valid (Procedure.months s.firstClaimRejected 6) ++
    regionalRow filed "Owner may file on first installment before full payment."
  let noDefault := regionalRow (filed && !can) "Default terminates right to maintain suit."
  if plan then ⟨src,[firstRow,dueOn s.delinquency.valid (Procedure.months s.delinquency 6) ++ parcelTest first,
    regionalRow s.redemption4216 "Post bond or pledge with collector. Minimum whole cents at filing and each subsequent checkpoint. Release at zero and renew on later excess." ++
      regionalAmount s.redemption4216 security ++ requirements.flatMap (fun (n,_) => regionalAmount can n) ++
      seek (can && requirements.any (fun v => v.1>v.2)) "Additional security required.",noDefault,loss]⟩
  else ⟨src,[firstRow,noDefault,loss,parcelTest s.penalty503AddedAndUpheld,parcelTest modern]⟩
def installedSuit (plan : Bool) : InstallmentRefundAction :=
  ⟨true,plan,!plan,⟨2024,4,3⟩,⟨2024,4,10⟩,⟨2024,5,1⟩,⟨2024,6,28⟩,⟨2024,12,28⟩,
    700000,900000,100000,[(600000,900000,0),(600001,900000,1)],false,false,true,8000,9200⟩
theorem security_renews_at_one_cent :
    ParcelRefund.minimumSecurity 600000 900000=0 ∧ ParcelRefund.minimumSecurity 600001 900000=1 := by decide +kernel
inductive SpecialAppearance where
  | extension583_230 | dismissalMotion | pleadingExtensionAfterDismissal | ordinaryGeneral | noAppearance
  deriving Repr, DecidableEq, ToJson, FromJson
structure RefundService where
  commencement : Date
  issued : Option Date
  served : Option Date
  returned : Option Date
  asOf : Date
  writtenStipulationThrough : Option Date
  appearance : SpecialAppearance
  deriving Repr, ToJson, FromJson
def refundServiceRows (src : String) (s : RefundService) : Plan RegionalEffect :=
  let limit := ParcelRefund.extendDay (Procedure.months s.commencement 12) s.writtenStipulationThrough
  let dates := [s.issued,s.served,s.returned,s.writtenStipulationThrough].all (fun d => d.all Date.valid) &&
    paidByDate s.asOf (some s.commencement)
  let complete := s.issued.any (fun t => paidByDate t (some s.commencement)) && s.served.any (fun t => paidByDate t s.issued) &&
    s.returned.any (fun t => paidByDate t s.served) && paidByDate limit s.returned
  let ordinary := s.appearance == .ordinaryGeneral
  ⟨src,[dueOn dates limit ++ regionalRow (dates && !complete && !ordinary && s.asOf.stamp>limit.stamp)
    "Dismiss on court or defendant motion. Stop further proceedings.",
    parcelTest ordinary,parcelTest (s.appearance == .extension583_230),parcelTest (s.appearance == .dismissalMotion),
    parcelTest (s.appearance == .pleadingExtensionAfterDismissal)]⟩

structure NeutralForum where
  municipalPlaintiffRefund : Bool
  partiesCountyOfSitus : List Nat
  trialCounty : Nat
  judgeCounty : Nat
  scheduled : Date
  judgeKnown : Date
  motionOn : Date
  partyOrCounselWithAffidavit : Bool
  masterCalendarTrial : Bool
  toMasterByAssignment : Bool
  trialOpenedOrHearingCommencedBeforeMotion : Bool
  partyOrSideMovedBefore : Bool
  courtConvenienceOrGoodCause : Bool
  deriving Repr, ToJson, FromJson
def neutralForumRows (src : String) (s : NeutralForum) : Plan RegionalEffect :=
  let applies := s.municipalPlaintiffRefund
  let barred := applies && s.partiesCountyOfSitus.contains s.judgeCounty
  let earlier := civilDay s.judgeKnown+10≤civilDay s.scheduled
  let timely := withinProgram s.judgeKnown s.scheduled s.motionOn &&
    (!earlier || civilDay s.motionOn+5≤civilDay s.scheduled) &&
    (!s.masterCalendarTrial || s.toMasterByAssignment) && !s.trialOpenedOrHearingCommencedBeforeMotion
  let recuse := barred && timely && s.partyOrCounselWithAffidavit && !s.partyOrSideMovedBefore
  ⟨src,[regionalRow (applies && !s.partiesCountyOfSitus.contains s.trialCounty) "Neutral county venue.",
    regionalRow barred "Judge disqualified.",regionalRow (barred && timely) "Oral or written motion without notice supported by affidavit.",
    regionalRow recuse "Master judge reassigns automatically. Otherwise transfer within court or Judicial Council chair assigns promptly. One motion per party and side.",
    regionalRow (recuse && s.courtConvenienceOrGoodCause) "Only limited continuance. Reassign promptly."]⟩
end TaxLaw.StateProcedureLaw
