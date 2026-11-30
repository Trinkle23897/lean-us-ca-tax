import TaxLaw.RecoveryOfCharitablePensions
import TaxLaw.MultiemployerOutlook

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California RetirementLaw EmployeePlan

structure UnionYearEvidence where
  startYear : Nat
  certifiedCritical : Bool
  declining : Bool
  currentAssets : Nat
  currentLiabilities : Nat
  activeWorkers : Nat
  inactiveWorkers : Nat
  deriving Repr, ToJson, FromJson

structure UnionSpecialAid where
  history : List UnionYearEvidence
  priorSuspensionApprovedAsOf20210311 : Bool
  continuouslyInsolventFromAfter20141216Through20210311AndUnterminated : Bool
  applying : Bool
  effectiveAward : Option Date
  recipientCompliant : Bool
  pre2021InterestBP : Nat
  allowedThirdSegmentBP : Nat
  inPayAtEffectiveAward : Bool
  previouslySuspended : Nat
  inInstallments : Bool
  deriving Repr, ToJson, FromJson

def eligibleHistoricalYears (s : UnionSpecialAid) :=
  s.history.filter (fun x => 2020 ≤ x.startYear && x.startYear ≤ 2022)

/-- PBGC permits the three criteria to be supported by different plan years. -/
def criticalForAid (s : UnionSpecialAid) :=
  let years := eligibleHistoricalYears s
  years.any (·.certifiedCritical) && years.any (fun x => 5*x.currentAssets < 2*x.currentLiabilities) &&
    years.any (fun x => 3*x.activeWorkers < 2*x.inactiveWorkers)

def specialAssistanceQualifies (s : UnionSpecialAid) :=
  (eligibleHistoricalYears s).any (·.declining) || criticalForAid s ||
   s.priorSuspensionApprovedAsOf20210311 ||
   s.continuouslyInsolventFromAfter20141216Through20210311AndUnterminated

def receivedAssistance (s : UnionSpecialAid) (first : Date) :=
  s.effectiveAward.any (fun d => d.valid && d.stamp ≥ 20210311 && d.stamp < (ISO.afterMonths first 12).stamp)

structure ParticipantSuspension where
  born : Date
  effective : Date
  benefitCents : Nat
  guaranteedCents : Nat
  proposedBeforeAgeLimitCents : Nat
  disability : Bool
  totalParticipants : Nat
  representativeSelectedInTime : Bool
  certifiedSolvencyAndContinuingNecessity : Bool
  aggregateAndEquitableLimitsAndPartition : Bool
  approvedWithNoticeAndVote : Bool
  participantsAndBeneficiaries : Nat
  rejecting : Nat
  aidPVIfDenied : Nat
  overrideAuthorized : Bool
  finallyAuthorized : Bool
  deriving Repr, ToJson, FromJson

def ageMonthsToLimit (x : ParticipantSuspension) :=
  let effective := 12*x.effective.year+x.effective.month
  let birth := 12*x.born.year+x.born.month
  min 60 (birth+960-effective)

def guaranteedMonthlyFloor (x : ParticipantSuspension) :=
  (11*x.guaranteedCents+9)/10

def proposedCutBeforeAge (x : ParticipantSuspension) :=
  if x.disability then 0 else min x.proposedBeforeAgeLimitCents (x.benefitCents-guaranteedMonthlyFloor x)

def limitForOlderWorkers (x : ParticipantSuspension) :=
  proposedCutBeforeAge x * ageMonthsToLimit x / 60

def systemicThreshold2025 := (1000*168600/117000)*1000000

def rejectsSuspension (x : ParticipantSuspension) :=
  decide (2*x.rejecting > x.participantsAndBeneficiaries)

def suspensionAuthorized (x : ParticipantSuspension) :=
  !rejectsSuspension x || (x.aidPVIfDenied > systemicThreshold2025 && x.overrideAuthorized)

structure UnionRecovery where
  planAt20060716 : Bool
  firstDay : Date
  contribution : CoveredContribution
  projectedCriticalFive : Bool
  certification : Date
  adoption : Option Date
  expirationForThreeQuarters : Option Date
  initialFundedBP : Nat
  initialSerious : Bool
  inabilityTimelyCertifiedAndStillEffective : Bool
  previouslyCritical : Bool
  noDeficiencyWithinTenOnExitTest : Bool
  noInsolvencyWithinThirty : Bool
  automaticAmortizationExtension : Bool
  priorExitByAutomaticExtension : Bool
  priorSuspensionStillBlocksExit : Bool
  suspension : Option ParticipantSuspension
  aid : UnionSpecialAid
  deriving Repr, ToJson, FromJson

def shortfallClear (q : UnionRecovery) :=
  q.noDeficiencyWithinTenOnExitTest && q.noInsolvencyWithinThirty

def statusAfterExit (o : Outlook) :=
  evaluate {o with
    firstDeficiencyIgnoringExtensions := none
    shortAssetsAndContributionsFiveYearsAll := false
    shortAssetsAndContributionsSevenYearsNonforfeitable := false
    timelyElectionProjectedCriticalFive := false}

def deemedCriticalAid (q : UnionRecovery) :=
  specialAssistanceQualifies q.aid && receivedAssistance q.aid q.firstDay && q.aid.recipientCompliant

def unionStatus2025 (q : UnionRecovery) : Option EmployeePlan.Condition := do
  guard (q.planAt20060716 && q.firstDay.valid2025 && q.certification.valid)
  let o := q.contribution.outlook
  if deemedCriticalAid q then return .criticalPlan
  let original := evaluate o
  if q.previouslyCritical then
    if !q.priorSuspensionStillBlocksExit && shortfallClear q &&
        (q.automaticAmortizationExtension || !critical o) then return statusAfterExit o
    else return if original == .declining then .declining else .criticalPlan
  if q.priorExitByAutomaticExtension && shortfallClear q then return statusAfterExit o
  return original

def lessRapidImprovement (q : UnionRecovery) :=
  q.initialSerious && (q.initialFundedBP ≤ 7000 || q.inabilityTimelyCertifiedAndStillEffective)

def improvementRateBP (q : UnionRecovery) :=
  let pct := if lessRapidImprovement q then 20 else 33
  let initial := q.initialFundedBP
  (initial*(100-pct) + pct*10000 + 99)/100

def nextUnionPeriod (q : UnionRecovery) : Option Date := do
  let adopted ← q.adoption
  let second := ISO.afterMonths adopted 24
  let exp := q.expirationForThreeQuarters.getD second
  guard (exp.valid && adopted.valid && q.firstDay.valid)
  let anchor := if exp.stamp < second.stamp then exp else second
  let opening := {q.firstDay with year := anchor.year}
  return if opening.stamp > anchor.stamp then opening else ISO.afterMonths opening 12

def unionSurcharge (q : UnionRecovery) : Option Nat := do
  let status ← unionStatus2025 q
  let x := q.contribution
  guard (x.notice.valid && x.on.valid && x.consistentAgreementEffective.all Date.valid)
  return surcharge status x.initialCriticalYear (if inSurcharge x then x.originalDollars else 0)

def currentSuspensionLimit (q : UnionRecovery) : Option Nat := do
  let status ← unionStatus2025 q
  let x ← q.suspension
  guard (x.born.valid && x.effective.valid2025 && x.effective.stamp ≥ x.born.stamp &&
    x.rejecting ≤ x.participantsAndBeneficiaries && 0 < x.participantsAndBeneficiaries)
  let can := status == .declining && !receivedAssistance q.aid q.firstDay &&
    x.certifiedSolvencyAndContinuingNecessity && x.aggregateAndEquitableLimitsAndPartition &&
    x.approvedWithNoticeAndVote && (x.totalParticipants < 10000 || x.representativeSelectedInTime) &&
    suspensionAuthorized x && x.finallyAuthorized
  return if can then limitForOlderWorkers x else 0
end TaxLaw.CorporateEarningsLaw
