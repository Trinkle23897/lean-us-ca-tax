import TaxLaw.FinalPetition
import TaxLaw.CaliforniaTaxDeficiency
import TaxLaw.AdministrativeRefundAppeals
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

-- The docket concerns one proposed assessment and one challenged portion.
-- A decision on this portion does not end the protest of the remainder.
structure DecisionOnProtest where
  notice : Disputes.Letter
  actedOnCents : Nat
  decisionCents : Nat
  appealInWriting : Bool
  deriving Repr, ToJson, FromJson
structure AppealDetermination where
  decided : Date
  petitionByTaxpayerOrFTB : Option Date
  rehearingOpinion : Option Date
  decidedCents : Nat
  deriving Repr, ToJson, FromJson
structure ProtestDocket where
  asOf : Date
  npa : Disputes.Letter
  proposedCents : Nat
  writtenProtest : Bool
  statesGrounds : Bool
  hearingRequestedInProtest : Bool
  action : Option DecisionOnProtest
  board : Option AppealDetermination
  noticeAndDemandMailed : Option Date
  uspsMarkOfDelivery : Bool
  ftbOrBoardCertificateOfMailing : Bool
  deriving Repr, ToJson, FromJson
def npaProtestPeriod (q : ProtestDocket) : Option Disputes.Timing := do
  guard (q.asOf.valid && q.npa.validDateMailed.stamp ≤ q.asOf.stamp)
  (Disputes.period .caNPA q.npa).toOption
def protestedOn (q : ProtestDocket) : Option Date := do
  let period ← npaProtestPeriod q
  let date ← q.npa.legallyFiledAt
  guard (q.writtenProtest && q.statesGrounds && date.stamp ≤ q.asOf.stamp && period.timely == some true)
  return date
def decisionIssued (q : ProtestDocket) : Option DecisionOnProtest := do
  let p ← protestedOn q
  let a ← q.action
  let d := a.notice.validDateMailed
  guard (d.valid && p.stamp ≤ d.stamp && d.stamp ≤ q.asOf.stamp && a.actedOnCents ≤ q.proposedCents)
  return a
def deficiencyAppealPeriod (q : ProtestDocket) : Option Disputes.Timing := do
  let a ← decisionIssued q
  (Disputes.period .caNOA a.notice).toOption
def appealedOn (q : ProtestDocket) : Option Date := do
  let a ← decisionIssued q
  let period ← deficiencyAppealPeriod q
  let date ← a.notice.legallyFiledAt
  guard (a.appealInWriting && date.stamp ≤ q.asOf.stamp && period.timely == some true)
  return date
def outstandingProtest (q : ProtestDocket) :=
  if (protestedOn q).isNone then 0
  else q.proposedCents - ((decisionIssued q).map (·.actedOnCents)).getD 0
theorem no_partial_action_extinguishes_remainder (q : ProtestDocket) (a : DecisionOnProtest)
    (h : (protestedOn q).isSome) (applied : decisionIssued q = some a)
    (partialAmount : a.actedOnCents < q.proposedCents) :
    outstandingProtest q > 0 ∧ outstandingProtest q + a.actedOnCents = q.proposedCents := by
  cases e : protestedOn q <;> simp [outstandingProtest, e, applied] at h ⊢
  omega
def decidedProtest (q : ProtestDocket) : Option AppealDetermination := do
  let filed ← appealedOn q
  let result ← q.board
  guard (result.decided.valid && filed.stamp ≤ result.decided.stamp && result.decided.stamp ≤ q.asOf.stamp)
  return result
def lastRehearingDay (q : ProtestDocket) : Option Date := do
  let result ← decidedProtest q
  withClosures (plusDays 30 result.decided) (some q.npa.holidays)
def petitionForRehearing (q : ProtestDocket) : Option Date := do
  let d ← decidedProtest q
  let petition ← d.petitionByTaxpayerOrFTB
  let last ← lastRehearingDay q
  guard (petition.valid && d.decided.stamp ≤ petition.stamp && petition.stamp ≤ last.stamp &&
    petition.stamp ≤ q.asOf.stamp)
  return petition
def lastAppealDay (q : ProtestDocket) : Option Date := do
  let d ← decidedProtest q
  let petition := petitionForRehearing q
  let validOpinion := d.rehearingOpinion.filter fun o =>
    o.valid && petition.any (fun p => p.stamp ≤ o.stamp) && o.stamp ≤ q.asOf.stamp
  guard (d.petitionByTaxpayerOrFTB.all (fun p => p.valid && d.decided.stamp ≤ p.stamp))
  let final ← Disputes.finalWhen ⟨d.decided,petition.isSome,validOpinion⟩
  if petition.isSome then return final
  lastRehearingDay q
structure FinalDeficiency where
  through : Date
  cents : Nat
  adjudicated : Bool
  deriving Repr, DecidableEq
def deficiencyCutoff (q : ProtestDocket) : Option FinalDeficiency := do
  if (protestedOn q).isNone then
    let p ← npaProtestPeriod q
    return ⟨p.bySpecifiedOrLaw,q.proposedCents,false⟩
  let decision ← decisionIssued q
  if (appealedOn q).isNone then
    let p ← deficiencyAppealPeriod q
    return ⟨p.bySpecifiedOrLaw,decision.decisionCents,false⟩
  let d ← decidedProtest q
  let endDate ← lastAppealDay q
  return ⟨endDate,d.decidedCents,true⟩
def finalDeficiency (q : ProtestDocket) :=
  (deficiencyCutoff q).filter (fun f => f.through.stamp < q.asOf.stamp)
def dueAfterAssessment (q : ProtestDocket) : Option Date := do
  let f ← finalDeficiency q
  let n ← q.noticeAndDemandMailed
  guard (f.cents > 0 && n.valid && f.through.stamp < n.stamp && n.stamp ≤ q.asOf.stamp &&
    n.year ≥ 1998 && (n.year < 2008 || q.uspsMarkOfDelivery))
  withClosures (plusDays 15 n) (some q.npa.holidays)

def contestedPortion : ProtestDocket :=
  ⟨⟨2025,11,24⟩,⟨⟨2025,1,2⟩,some ⟨2025,3,6⟩,some ⟨2025,3,6⟩,[]⟩,10000,true,true,true,
   some ⟨⟨⟨2025,4,1⟩,none,some ⟨2025,5,1⟩,[]⟩,7500,5200,true⟩,
   some ⟨⟨2025,7,1⟩,some ⟨2025,7,31⟩,some ⟨2025,10,21⟩,5000⟩,some ⟨2025,11,24⟩,true,true⟩
def silentProposal : ProtestDocket :=
  {contestedPortion with npa := {contestedPortion.npa with legallyFiledAt := none},action := none, board := none}
set_option maxRecDepth 30000 in
theorem partial_action_and_rehearing :
    let q := contestedPortion
    protestedOn q = some ⟨2025,3,6⟩ ∧
    protestedOn {q with npa := {q.npa with deadlineSpecified := none}} = none ∧
    outstandingProtest q = 2500 ∧
    finalDeficiency q = some ⟨⟨2025,11,20⟩,5000,true⟩ ∧
    finalDeficiency {q with asOf := ⟨2025,10,1⟩} = none ∧
    dueAfterAssessment q = some ⟨2025,12,9⟩ ∧
    finalDeficiency silentProposal = some ⟨⟨2025,3,6⟩,10000,false⟩ :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
