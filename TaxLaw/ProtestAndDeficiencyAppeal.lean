import TaxLaw.ContestedDeficiency
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

def proposedProtestRows (src : String) (q : ProtestDocket) : Plan Effect :=
  let proposal := npaProtestPeriod q
  let protested := (protestedOn q).isSome
  let decision := decisionIssued q
  let hasAction := decision.isSome
  let response := deficiencyAppealPeriod q
  let appealed := (appealedOn q).isSome
  let expired := (finalDeficiency q).isSome
  let timely (x : Option Disputes.Timing) (effective : Bool) (message : String) :=
    [clause x.isSome False (Effect.deadline ((x.map (·.ordinary)).getD q.asOf)),
     clause effective False (.instruction message)]
  let printed (x : Option Disputes.Timing) :=
    [clause x.isSome False (Effect.instruction "A filing on or before the date specified in the notice is also timely."),
     clause x.isSome False (.deadline ((x.map (·.bySpecifiedOrLaw)).getD q.asOf))]
  let timeLaw (x : Option Disputes.Timing) (active : Bool) :=
    [clause x.isSome False (Effect.instruction "Use the notice provisions effective for mailings after December 31, 1999."),
     clause (active && x.isNone) False (.review "Check mailing, effective filing, stated deadline, holiday calendar and any pre-2000 law.")]
  let rows := if src == "19041" then
    [directRow proposal.isSome "Taxpayer has 60 days from each NPA mailing to protest in writing to FTB stating grounds." ++
        timely proposal protested "Written protest with grounds is timely.",
     printed proposal, timeLaw proposal true]
   else if src == "19042" then
    [[clause (expired && !protested) False (.instruction "Without a timely protest the proposed assessment becomes final at expiration of the §19041 period."),
      clause (expired && !protested) False (.cents q.proposedCents)]]
   else if src == "19044" then
    [[clause protested False (.instruction "FTB must reconsider the deficiency."),
      clause (protested && q.hearingRequestedInProtest) False (.instruction "Grant taxpayer or authorized representatives an oral hearing outside Government Code Chapter 4.5 commencing at §11400.")],
     [clause protested False (.instruction "FTB may act in whole or part. Leave the unaddressed amount under protest."),
      clause protested False (.cents (outstandingProtest q))]]
   else
    [directRow hasAction "For this decided portion, appeal in writing to the board within 30 days from mailing of FTB's action." ++
       timely response appealed "Timely written appeal prevents finality of the FTB action." ++
       directRow (hasAction && !appealed && expired) "FTB's decision on this portion has become final.",
     [clause hasAction False (.instruction "FTB must show its last day to appeal in the notice of action."),
      clause (decision.any (fun a => a.notice.deadlineSpecified.isNone)) False (.review "Notice of action omitted the required last day.")],
     printed response,timeLaw response hasAction]
  ⟨src,rows⟩

def finalProtestRows (src : String) (q : ProtestDocket) : Plan Effect :=
  let filed := (appealedOn q).isSome
  let decision := (decidedProtest q).isSome
  let hearing := petitionForRehearing q
  let day := lastAppealDay q
  let f := finalDeficiency q
  let collection := f.any (·.cents > 0)
  let payment := dueAfterAssessment q
  let mailed := q.noticeAndDemandMailed.filter (fun n => n.valid && n.stamp ≤ q.asOf.stamp)
  let postmark := mailed.any (·.year ≥ 2008)
  let rows := if src == "19046" then
    [[clause filed False (Effect.instruction "Statutory BOE route requires two copies of the appeal and supporting papers mailed to Sacramento. On receipt the board supplies one copy of each to FTB in Sacramento."),
      clause ((appealedOn q).any (·.year ≥ 2018)) False (.review "Check successor Office of Tax Appeals filing procedures.")]]
   else if src == "19047" then
    [[clause filed False (.instruction "The board must hear and determine the appeal."),
      clause decision False (.instruction "Notify the taxpayer and FTB forthwith of the determination and reasons.")]]
   else if src == "19048" then
    [[clause decision False (.instruction "The determination becomes final at 30 days unless the taxpayer or FTB timely petitions for rehearing."),
      clause ((lastRehearingDay q).isSome) False (.deadline ((lastRehearingDay q).getD q.asOf)),
      clause hearing.isSome False (.instruction "A timely rehearing petition delays finality until 30 days after the board's opinion on the petition."),
      clause day.isSome False (.deadline (day.getD q.asOf)),
      clause (f.any (·.adjudicated)) False (.cents ((f.map (·.cents)).getD 0))]]
   else if src == "19049" then
    [[clause collection False (.instruction "FTB must mail notice and demand for the finally assessed amount. Payment falls due 15 days from notice and demand."),
      clause collection False (.cents ((f.map (·.cents)).getD 0)),
      clause payment.isSome False (.deadline (payment.getD q.asOf))],
     directRow (mailed.any (·.year ≥ 1998)) "Apply the 1997 amendments to notices issued from January 1, 1998.",
     [clause postmark False (.instruction "Obtain a postal marking on the letter, package or postcard showing the USPS delivery date."),
      clause (postmark && !q.uspsMarkOfDelivery) False (.review "Verify the missing postmark and the controlling payment deadline.")],
     directRow postmark "Apply the postmark amendment to notices issued from January 1, 2008."]
   else
    [directRow q.ftbOrBoardCertificateOfMailing "The FTB or board certificate of mailing of this article's notices is prima facie evidence of notice and assessment."]
  ⟨src,rows⟩

structure AdjustedCarryover where
  protest : ProtestDocket
  reportedOriginalOrAmended : Option Nat
  itemShownForSubsequentYear : Bool
  examinedCarryover : Nat
  fraudMalfeasanceOrMaterialMisrepresentation : Bool
  expressCodeOverride : Bool
  operativeLawForAffectedYear : Bool
  finalFederalAdjustmentForAffectedYear : Bool
  action19382 : Bool
  reportedOnLaterReturn : Option Nat
  deriving Repr, ToJson, FromJson
def proposedCarryover (q : AdjustedCarryover) :=
  q.itemShownForSubsequentYear && q.reportedOriginalOrAmended.any (· > q.examinedCarryover)
def finalCarryover (q : AdjustedCarryover) : Option Nat := do
  guard (proposedCarryover q && q.protest.proposedCents == q.examinedCarryover)
  let decision ← finalDeficiency q.protest
  guard (decision.adjudicated && outstandingProtest q.protest == 0)
  return decision.cents
def overrideCarryover (q : AdjustedCarryover) :=
  q.fraudMalfeasanceOrMaterialMisrepresentation || q.expressCodeOverride ||
    q.operativeLawForAffectedYear || q.finalFederalAdjustmentForAffectedYear || q.action19382
def carryoverCorrection (q : AdjustedCarryover) : Option Int := do
  let final ← finalCarryover q
  let shown ← q.reportedOnLaterReturn
  guard (!overrideCarryover q && shown != final)
  return (final : Int) - shown
def carryoverRows (src : String) (q : AdjustedCarryover) : Plan Effect :=
  let offer := proposedCarryover q
  let final := finalCarryover q
  let change := carryoverCorrection q
  let exception (applies : Bool) (why : String) := directRow (final.isSome && applies) why
  ⟨src,[
    [clause offer False (.instruction "FTB may mail a proposed carryover adjustment and adjusted amount, including on a federal-adjustment amended return."),
     clause offer False (.cents q.examinedCarryover)],
    directRow (q.itemShownForSubsequentYear && q.reportedOriginalOrAmended.isSome)
      "A carryover is a credit, loss, deduction or other item shown on an original or amended return for a later year.",
    directRow offer "Apply this article's deficiency procedures including protest and appeal except as provided here.",
    [clause final.isSome False (.instruction "Adjusted carryover becomes final following a final board determination under §19048."),
     clause final.isSome False (.cents (final.getD 0))],
    [clause final.isSome (overrideCarryover q) (.instruction "Binding and conclusive for Parts 10, 10.2 and 11."),
     clause (final.isSome && overrideCarryover q) False (.review "Resolve the exception before enforcing consistency with the board amount.")],
    exception q.fraudMalfeasanceOrMaterialMisrepresentation "Fraud, malfeasance or material factual misrepresentation.",
    exception q.expressCodeOverride "An express Revenue and Taxation Code override governs.",
    exception q.operativeLawForAffectedYear "Subject to law operative for an affected year.",
    exception q.finalFederalAdjustmentForAffectedYear "Subject to a final federal income tax adjustment for an affected year.",
    exception q.action19382 "Open to challenge in a §19382 action.",
    directRow final.isSome "Report the final adjusted amount on any subsequent original or amended return.",
    [clause change.isSome False (.instruction "Treat the required consistency adjustment as a mathematical error under §19051."),
     clause (change.any (· > 0)) False (.instruction "Increase the reported carryover."),
     clause (change.any (· < 0)) False (.instruction "Decrease the reported carryover."),
     clause change.isSome False (.cents ((change.getD 0).natAbs))],
    directRow offer "Subject to subdivision (c), preserve the determination, issuance, assessment, collection and validity of separate deficiencies."]⟩
def adjustedLoss : AdjustedCarryover :=
  ⟨{contestedPortion with proposedCents := 7500},some 11000,true,7500,false,false,false,false,false,some 9000⟩
set_option maxRecDepth 30000 in
theorem conclusive_carryover_requires_appeal :
    carryoverCorrection adjustedLoss = some (-4000) ∧
    carryoverCorrection {adjustedLoss with action19382 := true} = none ∧
    finalCarryover {adjustedLoss with protest := {silentProposal with proposedCents := 7500}} = none :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
