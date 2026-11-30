import TaxLaw.PlanGuarantee
import TaxLaw.CollectionLitigation
import TaxLaw.DeficiencySuspensions
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

structure PriorInstallmentDefault where
  precedingTaxYears : Nat
  spouse : Bool
  part : String
  missedRequiredReturn : Bool
  breachedTerm19008 : Bool
  deriving Repr, ToJson, FromJson
structure PaymentProposal where
  onDate : Date
  part : String
  individual : Bool
  jointReturn : Bool
  liabilityBeforeIncidentalsCents : Nat
  interestPenaltiesAdditionsAndAdditionalAmountsCents : Nat
  hardship : Bool
  facilitatesCollectionFinding : Bool
  unableToPayWhenDueFinding : Option Bool
  requestedInformationSubmitted : Bool
  history : List PriorInstallmentDefault
  fullPaymentRequiredInMonths : Option Nat
  agreesToComply : Bool
  deriving Repr, ToJson, FromJson
def personalPlanPart (p : String) := p == "10" || p == "10.2"
def entireProposalDebt (p : PaymentProposal) :=
  p.liabilityBeforeIncidentalsCents + p.interestPenaltiesAdditionsAndAdditionalAmountsCents
def defaultsInWindow (p : PaymentProposal) := p.history.filter fun h =>
  personalPlanPart h.part && (!h.spouse || p.jointReturn) && 1 ≤ h.precedingTaxYears && h.precedingTaxYears ≤ 5
def priorPaymentCompliance (p : PaymentProposal) : Additions.Compliance :=
  let recent := defaultsInWindow p
  ⟨recent.any (·.missedRequiredReturn),false,false,recent.any (·.breachedTerm19008)⟩
def guaranteedProposal (p : PaymentProposal) : Additions.Proposed :=
  -- The shared federal/state threshold takes dollars. Ceiling to an
  -- integer dollar preserves its inclusive comparison for cent inputs.
  ⟨p.onDate.valid && p.individual && personalPlanPart p.part && entireProposalDebt p > 0,
   (p.liabilityBeforeIncidentalsCents+99)/100,priorPaymentCompliance p,
   p.unableToPayWhenDueFinding,p.requestedInformationSubmitted,
   p.fullPaymentRequiredInMonths.getD 61,p.agreesToComply⟩
def mandatoryInstallment (p : PaymentProposal) := Additions.mustAccept false (guaranteedProposal p)
def discretionaryInstallment (p : PaymentProposal) :=
  p.onDate.valid && coveredFranchisePart p.part && entireProposalDebt p > 0 &&
    p.hardship && p.facilitatesCollectionFinding
theorem cents_at_guarantee_boundary (n : Nat) : (n+99)/100 ≤ 25000 ↔ n ≤ 2500000 := by omega
inductive InstallmentChange where
  | alter | modify | terminate | void
  deriving Repr, DecidableEq, ToJson, FromJson
structure InstallmentAct where
  change : InstallmentChange
  date : Date
  taxpayerNotice : Option Date
  explainsReason : Bool
  mutualConsent : Bool
  oldTermsBreached : Bool
  ftbDeterminesReasonableCause : Bool
  priorInformationInaccurateOrIncomplete : Bool
  ftbFindsSignificantFinancialChange : Bool
  missedInstallmentWhenDue : Bool
  requiredReturnNotFiled : Bool
  otherUnpaidOnDueDateCents : Nat
  failedToSupplyRequestedFinancialUpdate : Bool
  hardshipRequiredForModification : Bool
  hardshipOnModification : Bool
  deriving Repr, ToJson, FromJson
structure InstallmentAccount where
  today : Date
  proposal : PaymentProposal
  offerWithdrawn : Option Date
  rejected : Option Date
  agreed : Option Date
  act : Option InstallmentAct
  reviewFiled : Option Date
  reviewResolved : Option Date
  unpaidLiabilityCents : Nat
  unpaidTaxInterestPenaltiesCents : Nat
  fullyPaid : Option Date
  writtenLevyWaiverFiled : Option Date
  jeopardyFinding : Option Date
  previousOfferSameLiabilityRejected : Bool
  ftbElectsRepeatOfferException : Bool
  firstIssueOfExistingLevy : Option Date
  determination19371 : Option Date
  lastRepresentativeComplianceReview : Option Date
  deriving Repr, ToJson, FromJson
def exercisedBy (d : Date) (act : Option Date) := act.any (fun a => a.valid && a.stamp ≤ d.stamp)
def validPlanDates (q : InstallmentAccount) :=
  let resolutions := [q.offerWithdrawn,q.rejected,q.agreed].filterMap id
  let p := q.proposal
  coveredFranchisePart p.part && p.onDate.valid && q.today.valid && p.onDate.stamp ≤ q.today.stamp &&
   q.unpaidTaxInterestPenaltiesCents ≤ q.unpaidLiabilityCents &&
   (!exercisedBy q.today q.fullyPaid || q.unpaidLiabilityCents == 0) &&
   resolutions.length ≤ 1 && resolutions.all (fun d => d.valid && p.onDate.stamp ≤ d.stamp) &&
   q.act.all (fun a => a.date.valid && exercisedBy a.date q.agreed && a.taxpayerNotice.all Date.valid) &&
   [q.fullyPaid,q.writtenLevyWaiverFiled,q.jeopardyFinding,q.firstIssueOfExistingLevy,
    q.reviewFiled,q.reviewResolved,q.lastRepresentativeComplianceReview].all (fun d => d.all Date.valid) &&
   q.reviewResolved.all (fun d => q.reviewFiled.any (fun f => f.stamp ≤ d.stamp))
def activeAct (q : InstallmentAccount) :=
  q.act.filter (fun a => validPlanDates q && a.date.valid && a.date.stamp ≤ q.today.stamp &&
    exercisedBy a.date q.agreed)
def oldInstallmentAgreement (q : InstallmentAccount) :=
  q.agreed.any (fun d => d.valid && d.stamp ≤ q.today.stamp && d.year < 2024)
def advanceNotice30 (a : InstallmentAct) :=
  a.taxpayerNotice.any (fun n => n.valid && (plusDays 30 n).stamp ≤ a.date.stamp)
def endedByChange (a : InstallmentAct) := a.change == .terminate || a.change == .void
def reasonToChange (q : InstallmentAccount) (a : InstallmentAct) :=
  a.priorInformationInaccurateOrIncomplete || exercisedBy a.date q.jeopardyFinding ||
    a.ftbFindsSignificantFinancialChange || a.missedInstallmentWhenDue || a.requiredReturnNotFiled ||
    a.otherUnpaidOnDueDateCents > 0 || a.failedToSupplyRequestedFinancialUpdate
def paymentPlanChangeAllowed (q : InstallmentAccount) (a : InstallmentAct) :=
  let jeopardy := exercisedBy a.date q.jeopardyFinding
  let notice := advanceNotice30 a && a.explainsReason
  if oldInstallmentAgreement q then
    let default := a.oldTermsBreached && !a.ftbDeterminesReasonableCause
    a.mutualConsent || (endedByChange a && (jeopardy || (default && notice)))
  else if jeopardy && a.change == .terminate then true
  else a.change != .void && notice && reasonToChange q a &&
       (a.change == .terminate || !a.hardshipRequiredForModification || a.hardshipOnModification)
def effectiveInstallmentAct (q : InstallmentAccount) :=
  (activeAct q).filter (paymentPlanChangeAllowed q)
def installmentTerminated (q : InstallmentAccount) :=
  ((effectiveInstallmentAct q).filter endedByChange).map (·.date)
-- A taxpayer may challenge even a termination whose prerequisites
-- are in dispute. Use the reported action for review rights.
def reviewTrigger (q : InstallmentAccount) :=
  q.rejected.orElse (fun () => ((activeAct q).filter endedByChange).map (·.date))
def timelyPlanReview (q : InstallmentAccount) :=
  q.reviewFiled.filter fun f => f.valid && f.stamp ≤ q.today.stamp &&
    (reviewTrigger q).any (fun t => t.stamp ≤ f.stamp && f.stamp ≤ (plusDays 30 t).stamp)
def repeatRefusedOffer (q : InstallmentAccount) :=
  q.previousOfferSameLiabilityRejected && q.ftbElectsRepeatOfferException
def firstPlanExit (q : InstallmentAccount) : Option Date :=
  let exits := [q.fullyPaid,q.writtenLevyWaiverFiled,q.jeopardyFinding].filterMap id
  exits.foldl (fun earliest d => some (Procedure.earlier d earliest)) none
def paymentRestrictionPeriods (q : InstallmentAccount) : List PendingPeriod :=
  let decision := q.agreed.orElse (fun () => q.rejected.orElse (fun () => q.offerWithdrawn))
  let after := (reviewTrigger q).map (fun day => PendingPeriod.mk (plusDays 1 day) (some (plusDays 30 day)))
  [⟨q.proposal.onDate,decision⟩] ++
    (q.agreed.map (fun d => PendingPeriod.mk d (installmentTerminated q))).toList ++
    after.toList ++ ((timelyPlanReview q).map (fun d => PendingPeriod.mk d q.reviewResolved)).toList
def installmentStops (q : InstallmentAccount) : List StopInterval :=
  if !validPlanDates q || repeatRefusedOffer q then [] else
  (paymentRestrictionPeriods q).filterMap fun p => do
    let stay ← suspensionUntil p 0 q.today
    let some ending := (firstPlanExit q).filter (fun d => d.stamp ≤ q.today.stamp) | return stay
    guard (stay.first < civilDay ending)
    return {stay with afterLast := min stay.afterLast (civilDay ending),unresolved := false}
def leviableBeforeOffer (q : InstallmentAccount) :=
  q.firstIssueOfExistingLevy.any (fun d => d.valid && d.stamp < q.proposal.onDate.stamp)
def installmentLevyProhibited (q : InstallmentAccount) :=
  let today := civilDay q.today
  q.unpaidLiabilityCents > 0 && !leviableBeforeOffer q &&
    (installmentStops q).any (fun s => s.first ≤ today && today < s.afterLast)
def installmentRecoveryPeriod (q : InstallmentAccount) : Option Remedy.Expiry := do
  let t ← q.determination19371
  guard (validPlanDates q && t.valid && t.stamp ≤ q.today.stamp)
  return stayedLimit t (Procedure.months t 120) (installmentStops q)
end TaxLaw.StateProcedureLaw
