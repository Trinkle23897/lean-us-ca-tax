import TaxLaw.EligibilityOfBenefitPlans
import TaxLaw.ConditionsForCounseling
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

def stateExemptionRows (x : Application) : List Finding :=
  let amended := decide (x.eventStamp ≥ 20260930)
  let q := x.facts
  let r := readApplication amended x
  let recognized := r.bind (·.stateStatusAfterReinstatementTest)
  let ack := r.any (·.recognition.requiredInitialAcknowledgment)
  let discretion := r.any (·.recognition.retentionPermitted)
  let loss := q.subsequentFederalLoss
  let bar := fun (reason : TaxExempt.Loss) =>
    instructionIf (amended && loss == reason) "Discretionary preservation unavailable."
  [instructionIf (recognized == some true) "State exemption, subject to conditions and unrelated-business tax." ++
     instructionIf (recognized == some false) "No current state exemption under this application." ++
     reviewIf recognized.isNone "Check period, other qualifications, application route and notice.",
   instructionIf q.complete3500AndPositiveDetermination "Prescribed application submitted.",
   instructionIf (r.any (·.recognition.stateByDetermination)) "Independent determination granted.",
   instructionIf ack "IRS recognition route.",
   instructionIf (ack && q.deliveredToFTB == .individual) "Individual federal determination or ruling.",
   instructionIf (ack && q.deliveredToFTB == .coveredGroup true) "Group letter and subordinate coverage.",
   instructionIf ack "FTB must acknowledge effective no later than the following date." ++ countIf ack x.federalExemptionOrSubordinateStamp,
   instructionIf (TaxExempt.byLetter q && TaxExempt.blocked q) "Restore both state listings before acknowledgment.",
   instructionIf (ack && loss != .noLoss) "Notify FTB of federal suspension or revocation." ++
     instructionIf (ack && loss != .noLoss && q.noticeDelivered && !(discretion && q.ftbExercisesDiscretion))
       "Follow the loss on the federal-letter route.",
   instructionIf discretion "FTB may preserve the charitable exemption in its discretion.",
   bar .fraud,bar .diverted,bar .delinquent,bar .governance,
   instructionIf amended "FTB may prescribe evaluation procedures.",
   instructionIf q.ftbSeparateRevocation "Independent state revocation applies.",
   instructionIf x.statePreviouslySuspendedOrRevokedUnderB3Or4 "New compliance required for reinstatement.",
   instructionIf (r.any (·.retroactiveDeterminationPermitted)) "Retroactivity permitted." ++
     instructionIf (r.any (·.specialPriorDomesticDeterminationPermitted)) "Prior domestic exemption permits determination without a formal application.",
   instructionIf (r.any (·.ftbRulesPermitted)) "FTB may implement by regulation.",
   dateIf true ⟨2021,1,1⟩]

def registrationCure (q : AGAction) : List Finding :=
  let t := agDecision q
  let c := t.bind (·.lastDay)
  let w := t.bind (·.revokeEffectiveDay)
  let time := c.getD 0
  let early := q.ftbReceivedWrittenAGNotice.any (· < q.actEffective)
  [instructionIf t.isSome "Covered charitable corporation required to file.",
   instructionIf (t.isSome && q.exemptAndMissedRequiredRegistrationOrPeriodicReport) "Delinquency subject to notice and cure.",
   countIf c.isSome (q.ftbMailedIntentToRevoke.getD 0),
   instructionIf (t.any (·.agMustPromptlyNotifyBoardAndCorporation)) "Attorney General must promptly notify FTB and corporation.",
   countIf w.isSome (w.getD 0) ++ instructionIf w.isSome "Mandatory §23777 revocation day.",
   countIf c.isSome time,countIf (c.isSome && early) time,countIf (c.isSome && !early) time,
   instructionIf (t.any (·.earlierDisallowanceTreatedAsRevocation)) "Earlier disallowance counts as revocation." ++
     instructionIf (t.any (·.mayReestablishPriorStatus)) "May reestablish under §23778.",
   instructionIf t.isSome "Notice before, on or after the effective date."]

def federalOrdersAtState (x : Designations) : List Finding :=
  let z := restrictions true x
  let mandatory := overpaid x && !x.ordinaryClaimBarred
  let special := overpaid x && x.ordinaryClaimBarred && x.claimedBeforeEndOfYearFromLastFinding
  [instructionIf z.exemptionAndApplicationSuspended "Suspend exemption and its application.",
   instructionIf x.within501p2 "Apply the order to §23701.",
   instructionIf z.cannotDeductContributionsUnderRTCParts10and11 "Deny contribution deductions for Parts 10 and 11.",
   countIf (during x) (max 20031111 x.firstPublicationStamp) ++
     countIf (x.within501p2 && x.allRescindedStamp.isSome) (x.allRescindedStamp.getD 0),
   instructionIf z.challengeOfDesignationPeriodDenialOrSuspensionBarredHere "Order, suspension period and denial cannot be challenged in these liability proceedings.",
   instructionIf mandatory "Credit or refund with interest required." ++ amountIf mandatory x.incomeTaxOverpaymentDueToError,
   instructionIf x.exemptionSuspendedForOneOrMorePeriods "One or more suspended periods.",
   instructionIf x.everyDesignationFoundErroneousByAuthority "All designations found erroneous.",
   amountIf (overpaid x) x.incomeTaxOverpaymentDueToError,
   instructionIf special "Credit or refund with interest permitted despite ordinary bar." ++ amountIf special x.incomeTaxOverpaymentDueToError,
   instructionIf x.within501p2 "Orders before, on or after November 11, 2003."]

def creditAdviceHere (q : ConsumerAdvice) : List Finding :=
  let applies := q.publicEducationOrCounselingSubstantialPurpose
  let charity := applies && q.charity3orSocial4 == 3
  let civic := applies && q.charity3orSocial4 == 4
  let limit := counselingRate q
  [instructionIf (adviceDisqualifies q) "Counseling activity precludes exemption.",
   instructionIf (applies && !(practicesAllowed q.practice)) "§501(q)(1) practice failure under §23701.",
   instructionIf (applies && !(charity || civic)) "Neither §23701d nor §23701f.",
   countIf applies (q.practice.interests.filter (fun i => !stakePermitted i)).length,
   instructionIf (charity && q.solicitsDuringInitialCounselingOrService) "Solicitation barred." ++
     instructionIf (charity && 100*q.creditorRevenueFromPlanServices > limit*q.totalRevenue) "Creditor revenue exceeds limit.",
   instructionIf (charity && q.exemptCharityWithSubstantialPurposeOnFederalEnactmentOrJan2009CA)
     "Transitional definition tests status on January 1, 2009.",
   ratioIf charity limit 100 ++ instructionIf charity "Determine transition years from January 1, 2010.",
   instructionIf (civic && !q.noticeOfApplicationForCounselingRecognition) "Social welfare organization must give notice."]

theorem only_later_version_allows_preservation :
    ((readApplication false (notifyLoss false .other false)).bind (·.stateStatusAfterReinstatementTest)) = some false ∧
    ((readApplication true (notifyLoss true .other true)).bind (·.stateStatusAfterReinstatementTest)) = some true ∧
    (readApplication true (notifyLoss true .governance true)).isSome = false := by decide +kernel

theorem cure_on_last_day_avoids_revocation :
    ((agDecision (agClock 131)).bind (·.revokeEffectiveDay)) = none ∧
    ((agDecision (agClock 132)).bind (·.revokeEffectiveDay)) = some 132 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
