import TaxLaw.InterestAbatementGrounds
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

inductive AbatementPath where
  | independent | withProtest | withAppeal
  deriving Repr, DecidableEq, ToJson, FromJson
structure RequestedAbatement where
  interest : AbatementSlice
  paid : Bool
  refundDeadline : Option Date
  requested : Date
  asOf : Date
  path : AbatementPath
  relatingToProposal : Option ProtestDocket
  prescribedFormAndManner : Bool
  determinationMailed : Option Date
  deniedCents : Nat
  independentAppeal : Option Date
  adjudicatedAbuseOfDiscretion : Bool
  closures : Option (List Date)
  erroneousRefund : Option ErrantPayment
  deriving Repr, ToJson, FromJson
def proposalAtRequest (q : RequestedAbatement) :=
  q.relatingToProposal.map (fun docket => {docket with asOf := q.requested})
def priorFinalDecision (q : RequestedAbatement) :=
  ((proposalAtRequest q).bind finalDeficiency).filter (·.adjudicated)
def preFinalRequestBar (q : RequestedAbatement) :=
  (priorFinalDecision q).any (fun d => q.interest.accrued.stamp ≤ d.through.stamp)
def concernsProposedDeficiency (q : RequestedAbatement) :=
  match q.interest.ground with
  | .deficiency proposed _ _ => proposed
  | _ => q.relatingToProposal.isSome
def abatementSubmission (q : RequestedAbatement) :=
  let proposed := concernsProposedDeficiency q
  let joined := proposed && q.prescribedFormAndManner
  let docket := proposalAtRequest q
  let paidPeriod := !q.paid || q.refundDeadline.any (fun d => d.valid && q.requested.stamp ≤ d.stamp)
  let route := match q.path with
    | .independent =>
      q.paid || !proposed ||
        (docket.bind finalDeficiency).any (fun d => d.through.stamp < q.interest.accrued.stamp)
    | .withProtest => joined && docket.bind protestedOn == some q.requested
    | .withAppeal => joined && docket.bind appealedOn == some q.requested
  let determination := match q.interest.ground with
    | .federal f => f.issuedOn.valid && f.issuedOn.stamp ≤ q.requested.stamp
    | _ => true
  q.asOf.valid && q.requested.valid && q.requested.stamp ≤ q.asOf.stamp &&
    q.interest.accrued.valid && q.interest.accrued.stamp ≤ q.requested.stamp &&
    paidPeriod && route && determination && !preFinalRequestBar q
def abatementDecision (q : RequestedAbatement) (day : Date) :=
  q.determinationMailed.filter (fun d => d.valid && q.requested.stamp ≤ d.stamp && d.stamp ≤ day.stamp)
def separateAbatementAppeal (q : RequestedAbatement) :=
  abatementSubmission q && q.path == .independent && q.requested.year ≥ 1998
def abatementLastDay (q : RequestedAbatement) : Option Date := do
  guard (separateAbatementAppeal q && q.requested.year ≥ 2001 && q.deniedCents > 0)
  let notice ← abatementDecision q q.asOf
  withClosures (plusDays (if q.paid then 90 else 30) notice) q.closures
def abatementDeemedDenied (q : RequestedAbatement) (day : Date) :=
  separateAbatementAppeal q && q.requested.year ≥ 2001 && day.valid &&
    (Procedure.months q.requested 6).stamp < day.stamp && day.stamp ≤ q.asOf.stamp &&
    q.determinationMailed.all (fun d => d.valid && d.stamp > day.stamp)
def timelyAbatementAppeal (q : RequestedAbatement) :=
  q.independentAppeal.any fun appealed =>
    appealed.valid && appealed.stamp ≤ q.asOf.stamp &&
    (abatementDeemedDenied q appealed ||
     ((abatementDecision q appealed).isSome && (abatementLastDay q).any (·.stamp ≥ appealed.stamp)))
def denialJoinsAppeal (q : RequestedAbatement) :=
  let docket := q.relatingToProposal.map (fun d => {d with asOf := q.asOf})
  abatementSubmission q && q.path != .independent && q.deniedCents > 0 &&
    (abatementDecision q q.asOf).isSome && (docket.bind appealedOn).isSome
def appealedInterestAmount (q : RequestedAbatement) :=
  let amount := abatementCeiling q.interest
  if q.independentAppeal.any (abatementDeemedDenied q) then amount
  else min amount q.deniedCents
def appealUnderAbatementLaw (q : RequestedAbatement) :=
  timelyAbatementAppeal q || denialJoinsAppeal q
def abatementRows (src : String) (q : RequestedAbatement) : Plan Effect :=
  let request := abatementSubmission q
  let i := q.interest
  let maximum := abatementCeiling i
  let abatable := request && maximum > 0
  let appealed := appealUnderAbatementLaw q
  let independent := separateAbatementAppeal q
  let last := abatementLastDay q
  let denied := q.deniedCents > 0 && (abatementDecision q q.asOf).isSome
  let joined := q.path != .independent && request
  let silence := abatementDeemedDenied q q.asOf || q.independentAppeal.any (abatementDeemedDenied q)
  let dueDay (paid : Bool) :=
    [clause (q.paid == paid && last.isSome) False (Effect.days (if paid then 90 else 30)),
     clause (q.paid == paid && last.isSome) False (.deadline (last.getD q.requested))]
  let stateGround := match i.ground with | .deficiency .. | .delayedPayment19033 .. => true | _ => false
  ⟨src,[
    [clause abatable False (.instruction "FTB may abate all or part of the eligible interest."),
     clause abatable False (.cents maximum),
     clause (q.paid && q.refundDeadline.isNone) False (.review "Establish the claim deadline for paid interest.")],
    directRow (abatable && allowedGround i == 1) "Actual or proposed deficiency interest attributable to unreasonable error or delay in an official FTB ministerial or managerial act.",
    directRow (abatable && allowedGround i == 2) "Payment of §19033 tax delayed by a dilatory official FTB ministerial or managerial act.",
    directRow (abatable && allowedGround i == 3) "Interest on a related final federal change falls within the IRS §6404(e) abatement period and an open state assessment or refund year.",
    directRow request "Apply subdivision (b) restrictions and procedures to this request.",
    [clause (stateGround && qualifyingAgencyAct i) (!stateErrorConsidered i)
       (.instruction "State error follows written FTB contact and lacks significant taxpayer contribution."),
     clause (allowedGround i == 3) False (.instruction "Apply the separate federal abatement rule in (a)(3).")],
    [clause (independent && denied) False (.instruction "After FTB mails its denial the taxpayer may appeal separately unless the request belongs with the deficiency appeal."),
     clause (timelyAbatementAppeal q) False (.instruction "The separate appeal is timely.")],
    dueDay false, dueDay true,
    [clause appealed False (.instruction "The board reviews denial for abuse of discretion and may order abatement."),
     clause (appealed && q.adjudicatedAbuseOfDiscretion) False (.cents (appealedInterestAmount q))],
    [clause independent False (.instruction "Separate appeal authority applies to requests beginning January 1, 1998."),
     clause (independent && q.requested.year < 2001) False (.review "Use the prior appeal period for this pre-2001 request.")],
    [clause independent False (.deadline (Procedure.months q.requested 6)),
     clause silence False (.instruction "After six months without mailed determination, taxpayer may treat the request as denied and appeal.")],
    [clause joined False (.instruction "The request accompanies a timely §19041 protest or §19045 appeal in FTB-prescribed form."),
     clause (denialJoinsAppeal q) False (.instruction "The denied portion is part of the underlying deficiency appeal."),
     clause (preFinalRequestBar q) False (.instruction "After §19048 finality of the appealed deficiency, a later request cannot cover this pre-final accrual."),
     clause (request && (priorFinalDecision q).isSome) False (.instruction "This later request is confined to post-final interest.")],
    erroneousChargeRow (q.erroneousRefund.any (fun p => p.transfer != .credit)) (q.erroneousRefund.getD issuedToThirdParty),
    [clause (q.requested.valid && q.requested.year ≥ 2001) False (.instruction "Chapter 863 of 2000 applies to requests and appeals from January 1, 2001.")],
    directRow (i.taxableYearBegins.valid && i.taxableYearBegins.year ≥ 1998)
     "Apply the Chapter 600 of 1997 amendments from taxable years beginning January 1, 1998, subject to (b)(2)(C)."]⟩
def IRSabatementAppeal : RequestedAbatement :=
  ⟨federalInterestDay,false,none,⟨2024,6,30⟩,⟨2025,12,30⟩,.independent,none,true,some ⟨2024,12,1⟩,
   120,some ⟨2024,12,31⟩,true,none,none⟩
theorem paid_and_unpaid_abatement_appeals :
    let q := IRSabatementAppeal
    let later := {q with independentAppeal := some ⟨2025,3,1⟩}
    let paid := {later with paid := true, refundDeadline := some ⟨2025,1,1⟩}
    timelyAbatementAppeal q ∧ appealedInterestAmount q = 120 ∧
    !timelyAbatementAppeal later ∧ timelyAbatementAppeal paid ∧
    !timelyAbatementAppeal {paid with independentAppeal := some ⟨2025,3,2⟩} ∧
    !abatementDeemedDenied {q with determinationMailed := none} ⟨2024,12,30⟩ ∧
    abatementDeemedDenied {q with determinationMailed := none} ⟨2024,12,31⟩ :=
    by decide +kernel
def jointInterestRequest : RequestedAbatement :=
  {IRSabatementAppeal with
    interest := {stateInterestDay with ground := .deficiency true true true},
    requested := ⟨2025,3,6⟩,path := .withProtest,relatingToProposal := some contestedPortion,
    determinationMailed := some ⟨2025,4,1⟩,deniedCents := 12,independentAppeal := none}
set_option maxRecDepth 30000 in
theorem post_final_request_only_for_later_interest :
    let joint := jointInterestRequest
    let next := {joint with path := .independent,requested := ⟨2025,11,26⟩,determinationMailed := none}
    denialJoinsAppeal joint ∧ !abatementDeemedDenied joint joint.asOf ∧ preFinalRequestBar next ∧
    !abatementSubmission {next with interest := {next.interest with accrued := ⟨2025,11,20⟩}} ∧
    abatementSubmission {next with interest := {next.interest with accrued := ⟨2025,11,21⟩}} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
