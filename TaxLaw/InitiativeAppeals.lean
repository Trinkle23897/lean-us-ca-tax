import TaxLaw.VoluntaryInitiatives
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

def allowedVCIRelief (post : Bool) (p : VoluntaryInitiative) :=
  directRow (vciWaives post p) "Waive or abate this penalty attributable to the covered omission." ++
    [clause (vciWaives post p) False (Effect.cents p.outstandingRelatedPenaltyCents)]
def finalVCIRows (src : String) (p : VoluntaryInitiative) : Plan Effect :=
  let q := voluntaryClaim true p
  let applies := admittedVCI true p
  let row := directRow
  ⟨src,[
    row applies "Section 19764 requirements met. Election permitted.",
    row applies "Participation covers the elected taxable years.",
    allowedVCIRelief true p,
    row (applies && q.penalty19138or197775) "Section 19138 and 19777.5 penalties cannot be waived.",
    row applies "No criminal action on the issues of voluntary compliance.",
    row (applies && q.penaltyAfterJuly2011ForNonexemptAssessment && q.assessmentFinalBeforeSnapshot)
      "Late penalty on tax finally assessed before July 31, 2011 cannot be waived or abated." ++
      row (p.selfAssessedOnOriginalOrAmendedReturn.any (fun d => d.valid && d.stamp < 20110801))
        "Early original or amended return self-assessment excluded from this final-assessment restriction.",
    row applies "No refund or credit on amounts paid in connection with covered abusive transactions or offshore omissions."]⟩
structure VCIClaimReview where
  participation : VoluntaryInitiative
  claimFiled : Option Date
  ftbActionOnClaim : Option Date
  finalIRSDecisionSameTransactions : Option Date
  federalPenaltyAssessed : Bool
  allTaxInterestAndPenaltyPaid : Option Date
  noticeAndDemand : Option Date
  originalTax : Nat
  deniedClaimCents : Nat
  proposedAppeal : Date
  deriving Repr, ToJson, FromJson
def claimWait (q : VCIClaimReview) : Option Date := do
  let claim ← q.claimFiled
  let paid ← q.allTaxInterestAndPenaltyPaid
  guard (claim.valid && paid.valid)
  return Remedy.laterDate (Procedure.months claim 48) (Procedure.months paid 12)
def federalWait (q : VCIClaimReview) : Option Date :=
  (q.finalIRSDecisionSameTransactions.filter Date.valid).map (plusDays 180)
def alternativeWait (q : VCIClaimReview) : Option Date := do
  return Remedy.laterDate (← claimWait q) (← federalWait q)
def firstVCIAppeal (q : VCIClaimReview) : Option Date := do
  let claim ← q.claimFiled
  guard (claim.valid && q.ftbActionOnClaim.all (fun d => d.valid && claim.stamp ≤ d.stamp))
  let other := alternativeWait q
  let stop ← q.ftbActionOnClaim.map (fun d => Procedure.earlier d other) <|> other
  return plusDays 1 stop
def vciUnderpayment (q : VCIClaimReview) := max (q.participation.correctTax - q.originalTax) q.deniedClaimCents
def bothAppealGates (q : VCIClaimReview) :=
  paidByDate q.proposedAppeal (firstVCIAppeal q) && q.deniedClaimCents > 0 &&
    paidByDate q.proposedAppeal q.allTaxInterestAndPenaltyPaid
def appealVCIRows (src : String) (q : VCIClaimReview) : Plan Effect :=
  let p := q.participation
  let c := voluntaryClaim false p
  let applies := admittedVCI false p
  let without := applies && !p.preserveAppeal2004
  let appeal := applies && p.preserveAppeal2004
  let federal := appeal && q.finalIRSDecisionSameTransactions.any Date.valid
  let action := appeal && q.ftbActionOnClaim.any Date.valid
  let deadline := fun (d : Option Date) => [clause (appeal && d.any Date.valid) False (Effect.deadline (d.getD p.election))]
  let row := directRow
  ⟨src,[
    row applies "One of two mutually exclusive options under section 19754.",
    row without "Voluntary compliance without appeal.",
    row without "All otherwise eligible part penalties from the covered understatement." ++
      [clause (without && vciWaives false p) False (.cents p.outstandingRelatedPenaltyCents)],
    row without "Bar criminal action on the issues of voluntary compliance.",
    row (without && c.assessmentFinalBeforeSnapshot) "Exclusion for assessment final before December 31, 2003.",
    row without "No refund claim for these transaction payments.",
    row appeal "Voluntary compliance with appeal.",
    row appeal "Otherwise eligible part penalties except the former section 19164 accuracy penalty." ++
      [clause (appeal && vciWaives false p) False (.cents p.outstandingRelatedPenaltyCents)],
    row appeal "Bar criminal action for the years of voluntary compliance, subject to the statutory exceptions.",
    row (appeal && c.assessmentDueBeforeSnapshot) "Exclusion for assessment due and payable before December 31, 2003.",
    row appeal "Chapter 6 refund claim allowed. Earliest appeal day under these special waiting rules." ++ deadline (firstVCIAppeal q),
    row action "Board appeal permitted after FTB action on the refund claim." ++ deadline q.ftbActionOnClaim,
    row appeal "Alternatively pass the later of the two waiting periods." ++ deadline (alternativeWait q),
    deadline (federalWait q),
    deadline (claimWait q),
    row appeal "Subject to the section 19164 accuracy penalty.",
    row (action || federal) "Statutory accuracy-penalty assessment event.",
    row action "May assess upon FTB claim action.",
    row federal "May assess at final federal determination." ++
      row (federal && q.federalPenaltyAssessed) "Assessment mandatory without abatement.",
    row appeal "Disregard the qualified amendment. Underpayment is at least the denied refund." ++
      [clause appeal False (.cents (vciUnderpayment q))],
    row (appeal && q.noticeAndDemand.any Date.valid) "Penalty payable on notice and demand under section 19049." ++
      row (appeal && bothAppealGates q) "May join the penalty appeal to the paragraph (4) refund appeal under Chapter 6.",
    row true "Make one election for all governed tax years."]⟩
def vciPriorAppeal : VCIClaimReview :=
  ⟨initiativeCase false,some ⟨2004,9,1⟩,some ⟨2006,3,22⟩,some ⟨2007,6,1⟩,true,some ⟨2006,4,15⟩,
    some ⟨2006,3,23⟩,530000,14000,⟨2006,5,1⟩⟩
theorem first_board_or_last_independent_clock :
    let q := vciPriorAppeal
    firstVCIAppeal q = some ⟨2006,3,23⟩ ∧ bothAppealGates q ∧
    !bothAppealGates {q with proposedAppeal := ⟨2006,3,23⟩} ∧
    firstVCIAppeal {q with ftbActionOnClaim := none} = some ⟨2008,9,2⟩ ∧
    vciUnderpayment q = 14000 := by decide +kernel
theorem assessment_and_self_assessment_cutoffs :
    let q := {initiativeCase true with assessmentFinal := some ⟨2011,7,30⟩}
    !vciWaives true q ∧ vciWaives true {q with assessmentFinal := some ⟨2011,7,31⟩} ∧
    vciWaives true {q with selfAssessedOnOriginalOrAmendedReturn := some ⟨2011,7,29⟩} := by decide +kernel
end TaxLaw.StateProcedureLaw
