import TaxLaw.SharedInnocentSpouseRules
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

-- Ordinals use civilDay. Supply actual suspensions while the petition
-- period is running. Dates supplied as "notice" have the statutory mailing
-- attributes. The two state notices concern different periods.
structure SpouseProcedure where
  today : Date
  validFinalMailing : Option Date
  notifiedOtherOfClaim : Option Date
  qualifyingPetitionOrAppealPending : Bool
  timelyAppealByEither : Bool
  assessingRelatedLiability : Bool
  statutoryJeopardyOrTermination : Bool
  agreesAndFiledWrittenWaiver : Option Date
  daysTitle11ProhibitsPetition : Nat
  nowUnableToPetitionUnderTitle11 : Bool
  refundSuit6532ByEither : Bool
  refundForumAcquiredJurisdictionOverYear : Bool
  deriving Repr, ToJson, FromJson

def reviewRequested (ca : Bool) (q : JointDeficiency) :=
    let s := q.applicant
    q.equity.requestedFInForm || ((s.electedBInForm || s.electedCInForm) &&
      (ca || s.deficiencyAssertedByElection))

def waivedBy (x : SpouseProcedure) :=
   x.agreesAndFiledWrittenWaiver.any (fun d => d.valid && d.stamp≤x.today.stamp)

def claimWindow (ca : Bool) (q : JointDeficiency) (x : SpouseProcedure) : Returns.Appeal :=
   ⟨reviewRequested ca q && x.today.valid && q.applicant.election.valid &&
      q.applicant.election.stamp ≤ x.today.stamp,
    civilDay x.today,civilDay (Procedure.months q.applicant.election 6),
    (x.validFinalMailing.filter (fun d => d.valid && d.stamp≤x.today.stamp)).map civilDay,
    (x.notifiedOtherOfClaim.filter (fun d => d.valid && d.stamp≤x.today.stamp)).map civilDay,
    x.daysTitle11ProhibitsPetition,x.qualifyingPetitionOrAppealPending,
    x.statutoryJeopardyOrTermination,waivedBy x⟩

def reviewBy (ca : Bool) (q : JointDeficiency) (x : SpouseProcedure) : Option Date := do
  let a := claimWindow ca q x
  let mailed ← x.validFinalMailing
  let first ← a.noticeMailed
  let last ← (Returns.window ca a).nominalLastReview
  Returns.following (California.Statute.plusDays (last-first) mailed) q.applicant.holidays

def transferredJurisdiction (x : SpouseProcedure) :=
    x.refundSuit6532ByEither && x.refundForumAcquiredJurisdictionOverYear

def inReviewPeriod (ca : Bool) (q : JointDeficiency) (x : SpouseProcedure) :=
  let a := claimWindow ca q x
  let opened := a.today>a.sixMonthMark || a.noticeMailed.any (fun n => ca || a.today>n)
  let unexpired := a.noticeMailed.isNone || (reviewBy ca q x).any (fun d => x.today.stamp≤d.stamp)
  a.qualifyingRequest && opened && unexpired && (ca || !x.nowUnableToPetitionUnderTitle11)

def barredCollection (ca : Bool) (q : JointDeficiency) (x : SpouseProcedure) :=
   x.assessingRelatedLiability && (Returns.window ca (claimWindow ca q x)).noLevyOrCourtCollection

theorem hold_exceptions (ca : Bool) (q : JointDeficiency) (x : SpouseProcedure)
    (h : barredCollection ca q x) :
    x.assessingRelatedLiability ∧ ¬x.statutoryJeopardyOrTermination ∧
    (ca ∨ ¬waivedBy x) := by
  simp [barredCollection,Returns.window,claimWindow] at h
  grind

def reviewRowsUS (q : JointDeficiency) (x : SpouseProcedure) : ReliefRows :=
  let a := claimWindow false q x
  let ok := a.qualifyingRequest
  let endDate := reviewBy false q x
  let stop := barredCollection false q x
  let lost := transferredJurisdiction x
  [[guide ok False "Deficiency and election under (b) or (c), or request under (f)."],
   [guide (inReviewPeriod false q x) lost "May petition the Tax Court for relief in addition to other remedies."],
   [guide ok False "Petition after the earlier of final mailing and the six-month mark."],
   [clause (ok ∧ a.noticeMailed.isSome) False
       (.dayNumber "Certified or registered final mailing to last known address" (a.noticeMailed.getD 0))],
   [clause ok False (.dayNumber "Six months from filing" a.sixMonthMark)],
   [clause (ok ∧ endDate.isSome) False
       (.dayNumber "Last petition day, including supplied bankruptcy suspension and closed days"
           (civilDay (endDate.getD x.today)))],
   [guide stop False "Stay levy and court collection of related assessment. Apply rules like §7485."],
   [guide stop False "Proper court may enjoin levy or proceeding despite §7421(a).",
    guide (stop ∧ x.qualifyingPetitionOrAppealPending) lost
         "Tax Court may enjoin collection of the amount at issue on timely petition."],
   [guide ok False "Suspend the related §6502 collection limitation for statutory periods."],
   [guide stop False "Suspend while collection is prohibited and for sixty days thereafter."],
   [clause (ok ∧ waivedBy x) False (.dayNumber "Suspend from claim through sixty days after filed waiver"
        (civilDay (x.agreesAndFiledWrittenWaiver.getD x.today)+60))],
   [guide x.refundSuit6532ByEither False "Determine which years are within the refund forum."],
   [guide lost False "Tax Court loses jurisdiction to the extent acquired over the year."],
   [guide lost False "District Court or Court of Federal Claims takes jurisdiction over the petition."],
   [guide ok False "Tax Court must provide rules for adequate notice to the other filer and opportunity to join."],
   [guide ok False "Filer agreeing with determination may waive collection restrictions in writing, even before final mailing."],
   [clause (ok ∧ x.daysTitle11ProhibitsPetition>0) False
       (.suspendedDays (x.daysTitle11ProhibitsPetition+60))],
   [guide ok lost "Tax Court reviews the determination de novo."],
   [guide ok lost "Base review on the administrative record at determination."],
   [guide ok lost "Also consider newly discovered or previously unavailable evidence."]]

def boardCanDecide (q : JointDeficiency) (x : SpouseProcedure) :=
  let a := claimWindow true q x
  a.qualifyingRequest &&
    (Returns.window true a).earliestCADetermination.any (fun n => n≤a.today)

def otherCanAppeal (q : JointDeficiency) (x : SpouseProcedure) :=
  (claimWindow true q x).noticeMailed.isSome && inReviewPeriod true q x

def reviewRowsCA (q : JointDeficiency) (x : SpouseProcedure) : ReliefRows :=
   let a := claimWindow true q x
   let earliest := (Returns.window true a).earliestCADetermination
   let last := reviewBy true q x
   let ok := a.qualifyingRequest
   [[guide ok False "Election or equitable request starts state procedures."],
    [clause (ok ∧ earliest.isSome) False
       (.dayNumber "First permitted determination day following notice to the other filer" (earliest.getD 0)),
     guide ok (boardCanDecide q x) "FTB must wait before making the determination."],
    [guide ok False "Treat action as on a §19044 protest.",
     guide (ok ∧ last.any (fun d => d.stamp<x.today.stamp)) x.timelyAppealByEither
       "The unappealed action is final.",
     guide (otherCanAppeal q x) False "Other joint filer may appeal under §19045."],
    [guide (inReviewPeriod true q x) False "Applicant may appeal under §19045, including after six months of delay.",
     clause (ok ∧ last.isSome) False (.dayNumber "Last appeal day measured from mailing to both"
        (civilDay (last.getD x.today)))],
    [guide (barredCollection true q x) False "Stay levy and court collection until period closes or board appeal is final."],
    [guide (barredCollection true q x) False "Suspend the §19371 collection period while prohibited and sixty days more."]]

def spouseWaiting : SpouseProcedure :=
   ⟨⟨2027,8,19⟩,none,some ⟨2027,8,6⟩,false,false,true,false,none,0,false,false,false⟩

theorem two_different_notices :
    let q := spouseExample 10
    boardCanDecide q spouseWaiting=false ∧ otherCanAppeal q spouseWaiting=false ∧
    inReviewPeriod true q spouseWaiting=true ∧
    inReviewPeriod false q {spouseWaiting with today:=⟨2027,8,18⟩}=false ∧
    inReviewPeriod false q spouseWaiting=true := by decide +kernel
end TaxLaw.CodeConstructionLaw
