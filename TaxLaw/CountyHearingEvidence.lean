import TaxLaw.FederalRateYears
import TaxLaw.GoingIntoDefault

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

structure EscapeRefund where
  incorrectAssessmentForSameAuditedParty : Bool
  paid : Bool
  priorTaxYear : Bool
  refundClaimBarred5097 : Bool
  refundCents : Nat
  deriving ToJson, FromJson, Repr
structure EscapeAudit where
  assessmentFromAudit : Bool
  refunds : List EscapeRefund
  proposedCoveredYearsCents : List Nat
  penaltiesAndInterestCents : Nat
  deriving ToJson, FromJson, Repr
def availableOffset (x : EscapeAudit) : Nat :=
  let eligible := x.refunds.filter fun f =>
    f.incorrectAssessmentForSameAuditedParty && (!f.paid || (f.priorTaxYear && !f.refundClaimBarred5097))
  if x.assessmentFromAudit then (eligible.map (·.refundCents)).sum else 0
def proposedTotal (x : EscapeAudit) := x.proposedCoveredYearsCents.sum + x.penaltiesAndInterestCents
def auditResult533 (x : EscapeAudit) : List EstimateLine :=
  let d := proposedTotal x
  let credit := availableOffset x
  [installmentLine x.assessmentFromAudit (min d credit) ++ installmentLine x.assessmentFromAudit (d-credit),
   installmentLine (credit > d) (credit-d) ++
     taxLine (credit > d) "Notify the taxpayer of the excess and the right to file a §5096 or §5096.7 claim."]

theorem offset_preserves_claim (x : EscapeAudit) :
    let r := availableOffset x
    let q := proposedTotal x
    min q r + (r-q) = r ∧ min q r + (q-r) = q ∧ ((r-q) = 0 ∨ (q-r) = 0) := by
  dsimp only
  omega

inductive SubpoenaDelivery where
  | personally | sacramentoExecutiveDirectorOffice | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure ReductionWitness where
  boardEmployeeInReductionHearing : Bool
  served : SubpoenaDelivery
  days : Nat
  accompaniedByBoardFeeCents : Nat
  actualCostCents : Nat
  requestedByApplicant : Bool
  reductionGranted : Bool
  countyReimbursementAuthorizedCents : Nat
  additionalConsiderationPaidOrOffered : Bool
  receivedByEmployee : Bool
  deriving Repr, ToJson, FromJson
def calledToAppear (x : ReductionWitness) :=
  x.boardEmployeeInReductionHearing && x.served != .other && x.days>0 &&
    x.accompaniedByBoardFeeCents ≥ 20000*x.days
def witnessLine (x : ReductionWitness) : List EstimateLine :=
  let valid := x.boardEmployeeInReductionHearing && x.served != .other
  let duty := calledToAppear x
  let paid := x.accompaniedByBoardFeeCents
  let permission := duty && x.requestedByApplicant && x.reductionGranted
  [taxLine valid "Authorized service of a copy.",
   installmentLine valid (20000*x.days) ++ taxLine duty "Attend regardless of distance.",
   taxLine duty "Pay normal compensation during travel and attendance plus usual expenses and per diem." ++
     installmentLine duty (paid-x.actualCostCents),
   installmentLine permission (min x.countyReimbursementAuthorizedCents (min paid x.actualCostCents)),
   taxLine (duty && x.additionalConsiderationPaidOrOffered) "Misdemeanor by payer or offeror." ++
     taxLine (duty && x.receivedByEmployee) "Misdemeanor by recipient of extra consideration."]

structure SittingBoard where
  functioningBoards : Nat
  regularUnavailable : Bool
  designatedAlternateAvailable : Bool
  assignedByClerkFromSameOrOtherBoard : Bool
  deriving Repr, ToJson, FromJson
def temporaryBoards (x : SittingBoard) : List EstimateLine :=
  let multiple := x.functioningBoards > 1
  let vacant := x.regularUnavailable
  let rep := x.designatedAlternateAvailable
  [numbers multiple x.functioningBoards,
   taxLine multiple "Clerk may assign members of one board temporarily to another.",
   taxLine multiple "Supervisors may appoint alternates." ++
     taxLine (multiple && vacant && (rep || x.assignedByClerkFromSameOrOtherBoard)) "Alternate may act with full authority.",
   taxLine (x.functioningBoards == 1) "Supervisors may appoint alternates for the board." ++
     taxLine (x.functioningBoards == 1 && vacant && rep) "Alternate may act with full authority."]

structure MemberChallenge where
  affectedPartyAgentOrAssessor : Bool
  swornGroundsFiledAtFirstOpportunityBeforeHearing : Bool
  filed : Date
  servedAllAndMember : Option Date
  consentOrVerifiedAnswer : Option Date
  deniesDisqualification : Bool
  agreedQualifiedOtherMember : Bool
  deriving Repr, ToJson, FromJson
def memberReplyBy (x : MemberChallenge) : Option Date := do
  let d ← x.servedAllAndMember
  guard (x.affectedPartyAgentOrAssessor && x.swornGroundsFiledAtFirstOpportunityBeforeHearing && x.filed.valid && d.valid)
  let last := if x.filed.stamp > d.stamp then x.filed else d
  return California.Statute.plusDays 10 last
def hearingRecusal (x : MemberChallenge) : List EstimateLine :=
  let endDay := memberReplyBy x
  let d := endDay.getD x.filed
  let timely := endDay.isSome && x.consentOrVerifiedAnswer.any fun r =>
    r.valid && x.filed.stamp ≤ r.stamp && r.stamp ≤ d.stamp
  [taxLine endDay.isSome "Objection to board member filed with the clerk and served on every party and the member.",
   quarterDate endDay.isSome d ++ taxLine timely "Transmit the consent or verified answer to each appearing party.",
   taxLine (endDay.isSome && x.deniesDisqualification) "Member cannot decide own challenge." ++
    taxLine (endDay.isSome && x.agreedQualifiedOtherMember) "Agreed other member hears and decides." ++
    quarterDate (endDay.isSome && !x.agreedQualifiedOtherMember) (California.Statute.plusDays 5 d)]

structure JointCounties where
  entered1752_1ByOrdinance : List Nat
  meetingForParticipatingCounties : Bool
  candidate : Nat
  deriving Repr, ToJson, FromJson
def jointBoards (x : JointCounties) : List EstimateLine :=
  let count := x.entered1752_1ByOrdinance.eraseDups.length
  [numbers true count,
   taxLine (count ≥ 2 && x.meetingForParticipatingCounties) "Multijurisdictional assessment appeals board.",
   taxLine (x.entered1752_1ByOrdinance.contains x.candidate) "Participating county."]

end TaxLaw.IncomeDeductionsLaw
