import TaxLaw.JeopardyReviewClocks
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw
open California (Date)

def dataWithinReview (q : JeopardyReview) :=
  let chronological (a b : Option Date) := a.all (fun s => b.all (fun t => s.stamp ≤ t.stamp))
  chronological q.informationStatementIssuedOn q.informationStatementFurnishedOn &&
  chronological q.petitionToFTB q.ftbDetermined && chronological q.ftbDetermined q.ftbNotifiedTaxpayer &&
  chronological q.taxpayerAppealedOn q.board.determined && chronological q.board.determined q.board.taxpayerNotified &&
  chronological q.suitFiledOn q.properServiceDate && chronological q.properServiceDate q.court.determined &&
  (q.ftbNotifiedTaxpayer.isNone || q.ftbDetermined.isSome) &&
  (q.board.taxpayerNotified.isNone || q.board.determined.isSome) &&
  [q.informationStatementIssuedOn,q.informationStatementFurnishedOn,q.petitionToFTB,q.ftbDetermined,
   q.ftbNotifiedTaxpayer,q.taxpayerAppealedOn,q.board.determined,q.board.taxpayerNotified,
   q.suitFiledOn,q.properServiceDate,q.court.determined].all (fun d => d.all Date.valid)
def jeopardyAppealRows (src : String) (q : JeopardyReview) : Plan Effect :=
  let first := boardReviewStart q
  let entitled := first.isSome && dataWithinReview q
  let filed := entitled && (timelyJeopardyAppeal q).isSome
  let last := boardAppealEnd q
  ⟨src,[[clause entitled False (.instruction "Taxpayer may appeal the FTB petition action in the §19046 manner. Article 3 protest-appeal procedures also apply."),
    clause (entitled && last.isSome) False (.deadline (last.getD q.demand.today)),
    clause filed False (.instruction "Forward one copy of the appeal and supporting papers to FTB."),
    clause (filed && !q.twoCopiesOfAppealAndSupportMailedToSacramento) False
      (.review "Check two copies of the appeal and supporting papers to Sacramento and applicable successor agency procedures.")]]⟩
def promptDecisionRows (src : String) (q : JeopardyReview) : Plan Effect :=
  let d := q.demand
  let notice := reviewDemand q
  let applicable := d.articleAssessmentOn.any (postAmendmentAction d) || d.levyOn.any (postAmendmentAction d)
  let today := d.today
  let active := notice.isSome && dataWithinReview q
  let statement := informationStatementDue q
  let issued := filedByWindow notice statement today q.informationStatementIssuedOn
  let petition := active && (reviewPetition q).isSome
  let appealed := active && (timelyJeopardyAppeal q).isSome
  let action := active && (timelyJeopardySuit q).isSome
  let served := active && (servedJeopardySuit q).isSome
  let againstFTB := action && q.superiorActionFiledBy == .taxpayer
  let boardActed := active && (timelyBoardDecision q).isSome
  let courtActed := active && (superiorDetermination q).isSome
  let bExtra := q.board
  let cExtra := q.court
  let last (period : Option Date) := clause (active && period.isSome) False (Effect.deadline (period.getD today))
  let ended (period : Option Date) := active && period.any (fun e => e.stamp < today.stamp)
  let extension (stage : Bool) (decision : ExpeditedDecision) :=
     [clause (stage && reviewExtensionAllowed decision) False (Effect.instruction "On reasonable grounds on either party's request grant up to thirty additional days."),
      clause stage False (.days (expeditedDays decision)),
      clause (stage && decision.additionalDaysGranted > expeditedDays decision-60) False
        (.review "Check authority for an extension beyond the statutory allowance.")]
  let change (stage : Bool) (decision : ExpeditedDecision) :=
     [clause (stage && decision.jeopardyInapplicableCents > 0) False
       (Effect.instruction "May modify the amount subject to jeopardy insofar as the status is found inapplicable."),
      clause (stage && decision.jeopardyInapplicableCents > 0 &&
        decision.jeopardyInapplicableCents ≤ jeopardyTotal d) False
        (.cents (jeopardyTotal d - decision.jeopardyInapplicableCents))]
  let factors := "Consider all relevant factors, including jeopardy of collection, assets and the amount. Taxpayer bears proof of amount for jeopardy purposes."
  ⟨src,[
    [clause applicable False (.instruction "Chief Counsel or delegate must personally approve the jeopardy assessment in writing and likewise any levy less than thirty days after notice and demand."),
     clause (authorizedJeopardyAssessment d) False (.instruction "The personal assessment approval requirement is met."),
     clause (approvedOrMatureLevy d) False (.instruction "Levy meets the timing or personal approval requirement. Check independent stays."),
     clause ((applicable || notice.isSome) && !dataWithinReview q) False (.review "Verify expedited determination, filing and notice dates.")],
    directRow (active && !d.terminationDeclared) "The §19081 payment demand starts the levy period.",
    directRow (active && d.terminationDeclared) "The §19082 return and payment demand starts the levy period.",
    [clause active False (.instruction "Mail or issue a written statement of the relied-on information within five days."),
     last statement,clause (ended statement && issued.isNone) False (.instruction "No timely statement mailing or issuance shown.")],
    [clause active False (.instruction "Petition FTB on specified grounds within 30 days after furnishing or the last required statement day."),
     last (petitionWindowEnd q),
     clause petition False (.instruction "Also count as a §19041 protest. The petition creates no collection stay. See §19083.")],
    directRow (ended (petitionWindowEnd q) && !petition) "Absent a timely petition, FTB's jeopardy finding is final.",
    [clause petition False (.instruction "FTB reviews reasonableness and bears the burden of proving jeopardy. Government Code Chapter 4.5 does not govern the hearing."),
     clause (petition && q.oralHearingRequestedInPetition) False (.instruction "Grant an oral hearing to the taxpayer or authorized representative.")],
    [clause petition False (.instruction "Determine within 90 days, subject to additional time requested by the taxpayer in writing."),
     last (ftbMustReviewBy q)],
    directRow petition factors,
    [clause petition False (.instruction "Taxpayer may appeal under §19085 within sixty days after the earlier statutory trigger."),last (boardAppealEnd q)],
    [last (ftbReviewNotification q)],
    [last (dayAfterExpiry today (ftbMustReviewBy q))],
    [clause (ended (boardAppealEnd q) && !appealed) False (.instruction "FTB determination is final."),
     clause appealed False (.instruction "Appeal creates no collection stay. See §19083.")],
    [clause appealed False (.instruction "Board determines reasonableness. FTB bears proof of jeopardy."),
     last (boardDeterminationDue q)],
    change boardActed bExtra ++
      [clause (appealed && (deemedDeniedOn q).isSome) False (.instruction "Untimely or missing board action results in deemed denial.")],
    directRow appealed factors,
    extension appealed bExtra,
    [clause (active && (judicialReviewStart q).isSome) False (.instruction "Either party may sue the other for judicial review of reasonableness within sixty days of the earlier applicable trigger."),
     last (judicialReviewLimit q)],
    [last (boardReviewNotification q)],
    [last (deemedDeniedOn q)],
    [clause (ended (judicialReviewLimit q) && !action) False (.instruction "Board determination is final."),
     clause action False (.instruction "Suit creates no collection stay. See §19083.")],
    [clause served False (.instruction "Superior court must determine reasonableness within sixty days of proper service, subject to extension. FTB bears proof of jeopardy."),
     last (superiorReviewDue q)],
    change courtActed cExtra,
    directRow served factors,
    extension served cExtra,
    [clause action False (.instruction "File in superior court in Los Angeles, San Francisco, San Diego or Sacramento. Apply §§19387 and 19389."),
     clause (action && q.superiorCourtCounty == .other) False (.review "Verify statutory venue."),
     clause againstFTB False (.instruction "Serve complaint and summons on FTB or its executive officer. Furnish second copies to FTB. Attorney General or FTB counsel defends."),
     clause (againstFTB && !q.serviceOnFTB.any servedRefundComplaint) False (.review "Confirm service of both instruments."),
     clause (againstFTB && !q.serviceOnFTB.any (fun c => c.secondComplaintToFTB && c.secondSummonsToFTB)) False
       (.instruction "Furnish the additional copies. This duty is nonjurisdictional.")],
    directRow courtActed "Superior court determination is final and conclusive with no further judicial review.",
    directRow applicable "Apply the amendment to assessments or levies after October 10, 1999." ]⟩
set_option maxRecDepth 26000 in
theorem expedited_court_result :
    claimAt (decidePlan (promptDecisionRows "19084" expeditedDocket)) 22 1 =
      some (.enacted (.cents 67000)) ∧
    timelyJeopardySuit {expeditedDocket with suitFiledOn := some ⟨2026,4,11⟩} = none :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
