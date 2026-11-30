import TaxLaw.JeopardyIncomeDemand
import TaxLaw.FranchiseRefundCourt
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

inductive JeopardyCounty where
  | losAngeles | sanFrancisco | sanDiego | sacramento | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ExpeditedDecision where
  additionalDaysGranted : Nat
  requestedByEitherParty : Bool
  reasonableGrounds : Bool
  determined : Option Date
  taxpayerNotified : Option Date
  jeopardyInapplicableCents : Nat
  deriving Repr, ToJson, FromJson
structure JeopardyReview where
  demand : IncomeDemand
  informationStatementIssuedOn : Option Date
  informationStatementFurnishedOn : Option Date
  petitionToFTB : Option Date
  specifiesGrounds : Bool
  oralHearingRequestedInPetition : Bool
  additionalFTBDaysRequestedInWritingByTaxpayer : Nat
  ftbDetermined : Option Date
  ftbNotifiedTaxpayer : Option Date
  taxpayerAppealedOn : Option Date
  twoCopiesOfAppealAndSupportMailedToSacramento : Bool
  board : ExpeditedDecision
  superiorActionFiledBy : PetitionParty
  suitFiledOn : Option Date
  superiorCourtCounty : JeopardyCounty
  properServiceDate : Option Date
  serviceOnFTB : Option RefundComplaint
  court : ExpeditedDecision
  filingClosures : Option (List Date)
  courtFilingClosures : Option (List Date)
  deriving Repr, ToJson, FromJson
def observedBetween (start : Date) (through : Date) (d : Date) :=
  d.valid && start.stamp ≤ d.stamp && d.stamp ≤ through.stamp
def reviewDemand (q : JeopardyReview) :=
  (notifiedOfJeopardy q.demand).filter (·.stamp > 19991010)
def informationStatementDue (q : JeopardyReview) := (reviewDemand q).map (plusDays 5)
def petitionWindowEnd (q : JeopardyReview) : Option Date := do
  let due ← informationStatementDue q
  let start ← reviewDemand q
  let actual := q.informationStatementFurnishedOn.filter (observedBetween start q.demand.today)
  let endDay := plusDays 30 (Remedy.withConsent due actual)
  withClosures endDay q.filingClosures
def filedByWindow (start stop : Option Date) (today : Date) (filed : Option Date) : Option Date := do
  let first ← start
  let last ← stop
  filed.filter (fun d => observedBetween first last d && d.stamp ≤ today.stamp)
def reviewPetition (q : JeopardyReview) : Option Date := do
  guard q.specifiesGrounds
  let served ← reviewDemand q
  let actual := q.informationStatementFurnishedOn.filter (observedBetween served q.demand.today)
  let filed ← q.petitionToFTB
  let during (start : Date) :=
    (withClosures (plusDays 30 start) q.filingClosures).any (fun d => observedBetween start d filed)
  guard (filed.stamp ≤ q.demand.today.stamp && (actual.any during || (informationStatementDue q).any during))
  return filed
def ftbMustReviewBy (q : JeopardyReview) :=
  (reviewPetition q).map (plusDays (90+q.additionalFTBDaysRequestedInWritingByTaxpayer))
def actualNotification (first : Option Date) (today : Date) (decided communicated : Option Date) : Option Date := do
  let start ← first
  let decision ← decided.filter (observedBetween start today)
  communicated.filter (observedBetween decision today)
def ftbReviewNotification (q : JeopardyReview) :=
  actualNotification (reviewPetition q) q.demand.today q.ftbDetermined q.ftbNotifiedTaxpayer
def dayAfterExpiry (today : Date) (due : Option Date) :=
  (due.filter (fun d => d.stamp < today.stamp)).map (plusDays 1)
def firstTrigger (a b : Option Date) : Option Date :=
  if let some d := a then some (Procedure.earlier d b) else b
def boardReviewStart (q : JeopardyReview) :=
  firstTrigger (ftbReviewNotification q) (dayAfterExpiry q.demand.today (ftbMustReviewBy q))
def sixtyDaysAfter (start : Option Date) (holidays : Option (List Date)) :=
  start.bind (fun d => withClosures (plusDays 60 d) holidays)
def boardAppealEnd (q : JeopardyReview) := sixtyDaysAfter (boardReviewStart q) q.filingClosures
def timelyJeopardyAppeal (q : JeopardyReview) :=
  filedByWindow (boardReviewStart q) (boardAppealEnd q) q.demand.today q.taxpayerAppealedOn
def reviewExtensionAllowed (r : ExpeditedDecision) := r.requestedByEitherParty && r.reasonableGrounds
def expeditedDays (r : ExpeditedDecision) :=
  60 + if reviewExtensionAllowed r then min 30 r.additionalDaysGranted else 0
theorem expedited_day_bounds (r : ExpeditedDecision) : 60 ≤ expeditedDays r ∧ expeditedDays r ≤ 90 := by
  unfold expeditedDays
  split <;> omega
def boardDeterminationDue (q : JeopardyReview) :=
  (timelyJeopardyAppeal q).map (plusDays (expeditedDays q.board))
def timelyBoardDecision (q : JeopardyReview) :=
  filedByWindow (timelyJeopardyAppeal q) (boardDeterminationDue q) q.demand.today q.board.determined
def deemedDeniedOn (q : JeopardyReview) :=
  if (timelyBoardDecision q).isSome then none
  else dayAfterExpiry q.demand.today (boardDeterminationDue q)
def boardReviewNotification (q : JeopardyReview) :=
  actualNotification (timelyJeopardyAppeal q) q.demand.today q.board.determined q.board.taxpayerNotified
def judicialReviewStart (q : JeopardyReview) := firstTrigger (boardReviewNotification q) (deemedDeniedOn q)
def judicialReviewLimit (q : JeopardyReview) := sixtyDaysAfter (judicialReviewStart q) q.courtFilingClosures
def timelyJeopardySuit (q : JeopardyReview) :=
  if q.superiorActionFiledBy == .other then none else
    filedByWindow (judicialReviewStart q) (judicialReviewLimit q) q.demand.today q.suitFiledOn
def servedJeopardySuit (q : JeopardyReview) : Option Date := do
  let filed ← timelyJeopardySuit q
  guard (q.superiorCourtCounty != .other &&
    (q.superiorActionFiledBy != .taxpayer || q.serviceOnFTB.any servedRefundComplaint))
  q.properServiceDate.filter (observedBetween filed q.demand.today)
def superiorReviewDue (q : JeopardyReview) := (servedJeopardySuit q).map (plusDays (expeditedDays q.court))
def superiorDetermination (q : JeopardyReview) : Option Date := do
  let day ← servedJeopardySuit q
  q.court.determined.filter (observedBetween day q.demand.today)

def expeditedDocket : JeopardyReview :=
  ⟨collectionThreat,some ⟨2025,7,2⟩,some ⟨2025,7,7⟩,some ⟨2025,8,6⟩,true,true,0,
    some ⟨2025,9,16⟩,some ⟨2025,9,25⟩,some ⟨2025,11,10⟩,true,
    ⟨30,true,true,none,none,0⟩,.taxpayer,some ⟨2026,4,10⟩,.sacramento,
    some ⟨2026,4,13⟩,some complaintExample,⟨15,true,true,some ⟨2026,6,18⟩,none,70000⟩,none,none⟩
set_option maxRecDepth 24000 in
theorem petition_appeal_default_and_court :
    let q := expeditedDocket
    petitionWindowEnd q = some ⟨2025,8,6⟩ ∧
    reviewPetition {q with informationStatementFurnishedOn := some ⟨2025,9,2⟩} = none ∧
    boardReviewStart q = some ⟨2025,9,25⟩ ∧
    boardReviewStart {q with ftbNotifiedTaxpayer := none} = some ⟨2025,11,5⟩ ∧
    deemedDeniedOn q = some ⟨2026,2,9⟩ ∧
    judicialReviewLimit q = some ⟨2026,4,10⟩ ∧
    judicialReviewStart {q with board := {q.board with determined := some ⟨2026,2,8⟩}} = none ∧
    superiorReviewDue q = some ⟨2026,6,27⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
