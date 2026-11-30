import TaxLaw.AdditionalLocalMaximumRates
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive LandVoter where
  | individual | partnerOrCotenant | empoweredCorporateOfficer | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure RateVoter where
  specialQualificationsMet : Option Bool
  inhabitantsRegistered : Bool
  registeredResident : Bool
  lastRollOwnerStillOwns : Bool
  representsLastRollOwner : Bool
  representsNextRollSuccessor : Bool
  voter : LandVoter
  oneBallotForOwner : Bool
  deriving Repr, ToJson, FromJson
def rateVoterRows (src : String) (x : RateVoter) : Plan RegionalEffect :=
  let owner := if x.lastRollOwnerStillOwns then x.representsLastRollOwner else x.representsNextRollSuccessor
  let landVote := owner && x.oneBallotForOwner && x.voter != .other
  let eligible := x.specialQualificationsMet.getD (if x.inhabitantsRegistered then x.registeredResident else landVote)
  ⟨src,[regionalRow eligible "Qualified vote.",regionalRow owner "Represents a landowner."]⟩
structure MaximumElection where
  newAgency : Bool
  formationElection : Bool
  articleFiveOnly : Bool
  changingMaximum : Bool
  apportionsImprovementServices : Bool
  totalPPM : Nat
  maximumWithoutDistrictPPM : Nat
  improvementForVoterApprovedBond : Bool
  compliantElection : Bool
  proposalStatesRate : Bool
  yesQualified : Nat
  qualifiedVoting : Nat
  proposedMaximumPPM : Nat
  specifiedPurpose : Bool
  requestedPurposeMatches : Bool
  completed : Bool
  sunset : Option Date
  asOf : Date
  deriving Repr, ToJson, FromJson
def electionProposalRows (src : String) (x : MaximumElection) : Plan RegionalEffect :=
  let approved := x.compliantElection && x.proposalStatesRate && LevyAuthority.elected x.yesQualified x.qualifiedVoting
  let apportions := x.apportionsImprovementServices && x.totalPPM≤x.maximumWithoutDistrictPPM
  let bound := !apportions && !x.improvementForVoterApprovedBond
  if src == "2286" then
    ⟨src,[regionalRow (bound && x.newAgency && !x.articleFiveOnly) "Approve maximum before levy." ++
      regionalRow (bound && x.formationElection) "Include maximum in formation question.",
      regionalRow (bound && !x.newAgency && x.changingMaximum) "Governing body calls a special election.",
      ppmRow (bound && approved) x.proposedMaximumPPM,
      regionalRow apportions "Cost-apportioning improvement district excepted.",
      regionalRow x.improvementForVoterApprovedBond "Electorate-approved bond improvement district excepted."]⟩
  else
    let limit := LevyAuthority.approvedPurpose approved (x.specifiedPurpose && x.requestedPurposeMatches)
      x.completed (x.sunset.any (fun d => d.stamp ≤ x.asOf.stamp)) x.proposedMaximumPPM
    ⟨src,[historicalBound x.specifiedPurpose,regionalRow x.specifiedPurpose "Submit purpose and maximum to qualified voters.",
      regionalRow x.specifiedPurpose "Use Article 6 election procedures.",ppmRow x.specifiedPurpose limit,
      regionalRow x.completed "Additional rate terminates upon accomplishment.",
      dueOn x.sunset.isSome (x.sunset.getD x.asOf)]⟩
structure FormationConsent where
  voterId : Nat
  date : Date
  ppm : Nat
  agencyBallotForm : Bool
  nameAndAddress : Bool
  notarized : Bool
  deriving Repr, ToJson, FromJson
structure FormationPetition where
  formed : Date
  withoutElection : Bool
  electors : List Nat
  proposedPPM : Nat
  forms : List FormationConsent
  clerkCheckedSignaturesAndCoverage : Bool
  deriving Repr, ToJson, FromJson
def petitionPassed (x : FormationPetition) :=
  x.withoutElection && x.clerkCheckedSignaturesAndCoverage && !x.electors.isEmpty &&
  x.electors.all (fun v => x.forms.any (fun p => p.voterId == v)) &&
  x.forms.all (fun p => x.electors.contains p.voterId && p.ppm == x.proposedPPM &&
    p.agencyBallotForm && p.nameAndAddress && p.notarized && DefaultSale.noticeWindow 0 30 x.formed p.date)
def formationRateRows (src : String) (x : FormationPetition) : Plan RegionalEffect :=
  ⟨src,[dueOn x.withoutElection (California.Statute.plusDays 30 x.formed) ++
     regionalRow (petitionPassed x) "Formation agency declares approved." ++ ppmRow (petitionPassed x) x.proposedPPM,
    regionalRow x.withoutElection "County clerk verifies signatures and all electors before approval. Use agency ballot language."]⟩
def consentToLevy (received : Date) : FormationPetition :=
  ⟨⟨1974,5,1⟩,true,[1],200,[⟨1,received,200,true,true,true⟩],true⟩
theorem last_day_all_signers :
    petitionPassed (consentToLevy ⟨1974,5,31⟩) = true ∧
    petitionPassed (consentToLevy ⟨1974,6,1⟩) = false ∧
    petitionPassed {consentToLevy ⟨1974,5,31⟩ with electors := [1,2]} = false := by decide +kernel

structure RatePolling where
  noElectionProcedure : Bool
  called : Date
  mailedSpecified : Option Bool
  approvedMail2287 : Bool
  poll : Date
  indexBoardsPrecinctsAndMail : Date
  electorSnapshot : Date
  billPresented : Option Nat
  deriving Repr, ToJson, FromJson
def ratePollingRows (src : String) (x : RatePolling) : Plan RegionalEffect :=
  let b := x.noElectionProcedure
  ⟨src,[regionalRow b "County elections official conducts poll.",
    parcelTest (b && x.mailedSpecified.isSome && DefaultSale.noticeWindow 74 120 x.called x.poll) ++
      startsOn b (California.Statute.plusDays 74 x.called) ++ dueOn b (California.Statute.plusDays 120 x.called),
    parcelTest (b && DefaultSale.noticeWindow 15 30 x.indexBoardsPrecinctsAndMail x.poll &&
      DefaultSale.noticeWindow 30 30 x.electorSnapshot x.poll) ++
      regionalRow b "Compile electorate index, organize boards and precincts as needed, mail ballots or samples.",
    regionalRow b "Apply general-election calling, conduct and canvass except as specified.",
    regionalAmount (b && x.billPresented.isSome) (x.billPresented.getD 0),
    regionalRow (b && x.approvedMail2287) "Mail each qualified voter without application and canvass under Elections Code 3000 and 15000 et seq."]⟩

structure TransferredService where
  service : Bool
  taxResponsibility : Bool
  organizationChange : Bool
  year : Nat
  lastYearCost : Nat
  untransferableAdministrationAndCapital : Nat
  senderLastYearAssessed : Nat
  senderPPM : Nat
  adjustmentYear : Nat
  actualReceiverCost : Nat
  receiverAssessed : Nat
  earlierReceiverPPM : Nat
  leviedPPM : Option Nat
  controllerReviewed : Bool
  refused : Bool
  deriving Repr, ToJson, FromJson
def retainedTen (expenses untransferable : Nat) := min (10*untransferable) expenses
theorem retained_within_tenth (c n : Nat) : retainedTen c n ≤ c := Nat.min_le_right _ _
def transferredRateRows (src : String) (x : TransferredService) : Plan RegionalEffect :=
  let b := LevyAuthority.functional x.service x.taxResponsibility x.organizationChange
  let kept := (retainedTen x.lastYearCost x.untransferableAdministrationAndCapital : Rat)/10
  let deduction := (x.lastYearCost : Rat)-kept
  if src == "2307" then
    let ok := x.untransferableAdministrationAndCapital ≤ x.lastYearCost && x.senderLastYearAssessed>0
    let next := (x.senderPPM : Rat) - 1000000*deduction/x.senderLastYearAssessed
    ⟨src,[startsOn b ⟨x.year+1,7,1⟩,regionalAmount b x.lastYearCost,measured b kept,measured b deduction,
      ppmRow (b && ok && next≥0) next ++ seek (b && (!ok || next<0)) "Reconcile sender costs and last full year's rate and base."]⟩
  else
    let maximum := (x.earlierReceiverPPM : Rat) + 1000000*(x.actualReceiverCost : Rat)/x.receiverAssessed
    let ok := b && x.receiverAssessed>0
    let first := x.adjustmentYear == x.year+1
    ⟨src,[historicalBound b ++ ppmRow (ok && first) maximum ++
      regionalRow (b && !first) "Section 2309 allows adjustment only in the first full fiscal year after transfer." ++
      seek (b && !ok) "Verify receiving tax base.",
      excessAudit (b && x.leviedPPM.isSome) (ok && x.controllerReviewed && (x.leviedPPM.getD 0 : Nat) > maximum) x.refused]⟩
end TaxLaw.StateProcedureLaw
