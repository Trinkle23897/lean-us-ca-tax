import TaxLaw.CarrierPrices
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
structure Poll where
  yes : Nat
  ofTotal : Nat
  deriving ToJson, FromJson, Repr
def validCount (p : Poll) := p.ofTotal > 0 && p.yes ≤ p.ofTotal
def majority (p : Poll) := validCount p && 2*p.yes > p.ofTotal
def superVote (p : Poll) := validCount p && 3*p.yes ≥ 2*p.ofTotal
structure Measure where
  specificPurpose : Bool
  city : Bool
  qualifiedVotingInProperAreaAfterApproval : Bool
  conformingOrdinanceOtherThanRateAndVotesAndPlan : Bool
  governingAll : Poll
  electorate : Poll
  earlierCountedPPM : Nat
  proposedPPM : Nat
  describesSpecificProjects : Bool
  deriving Repr, ToJson, FromJson
def usual (x : Measure) :=
  x.qualifiedVotingInProperAreaAfterApproval && x.conformingOrdinanceOtherThanRateAndVotesAndPlan &&
  x.proposedPPM > 0 && x.proposedPPM % 1250 == 0 && Local.capOK (x.earlierCountedPPM+x.proposedPPM) &&
  superVote x.governingAll &&
  if x.specificPurpose then x.describesSpecificProjects && superVote x.electorate else majority x.electorate
def countyOrdinary : Article "CA:7285" :=
  ⟨direct (fun x => !x.city && !x.specificPurpose) usual⟩
def cityOrdinary : Article "CA:7285.9" :=
  ⟨direct (fun x => x.city && !x.specificPurpose) usual⟩
def countySpecific : Article "CA:7285.5" :=
  ⟨direct (fun x => !x.city && x.specificPurpose)
    (fun x : Measure => (usual x,"Limited to approved area and purposes"))⟩
def citySpecific : Article "CA:7285.91" :=
  ⟨direct (fun x => x.city && x.specificPurpose) usual⟩
def maximum : Article "CA:7285.3" := ⟨Local.districtCap.rule⟩
def otherCityAuthority : Article "CA:7285.92" :=
  ⟨onFacts (fun rate : Nat => ("Additional to specified chapters",Local.capOK rate))⟩
def sanMateoSchools : Article "CA:7285.8" :=
  ⟨direct (fun authorizedRestrictedPart16VoteAndBoard : Bool × Poll =>
    authorizedRestrictedPart16VoteAndBoard.1 && superVote authorizedRestrictedPart16VoteAndBoard.2)
    (fun _ => (5000,"Public K-12 in county. No increased entitlement from excess. Supplement school allocations."))⟩
theorem majority_but_not_special (p : Poll) (y : 2*p.yes > p.ofTotal)
    (z : 3*p.yes < 2*p.ofTotal) : majority p = true ∧ superVote p = false := by
  simp only [majority,superVote,validCount,Bool.and_eq_true,decide_eq_true_eq]; grind
theorem no_plan (e : Measure) (s : e.specificPurpose) (a : e.describesSpecificProjects = false) :
    usual e = false := by simp [usual,s,a]
inductive LimitType where
  | individual | combined | aggregateForThisIssuer
  deriving Repr
structure Power where
  issuer : String
  statutoryPurpose : String
  maxPPM : Nat
  earliestBallotHere : Date
  lastApprovalHere : Option Date
  excludedFromFutureCountExpressly : Bool
  typeOfLimit : LimitType := .individual
  requiredSpecial : Option Bool := none
  repealsMeasureH : Bool := false
  disallowedAfter103350b : Bool := false
  twoThirds : Bool := false
structure Ballot where
  issuer : String
  purposesMeetGrant : Bool
  specific : Bool
  vote : Date
  approvedLocallyIncludingBoardAndQualifiedBallots : Bool
  directors : Poll
  repealsH : Bool
  alreadyImposed103350b : Bool
  conformsApartFromCap : Bool
  priorPPM : Nat
  ownPriorUnderSectionPPM : Nat
  newPPM : Nat
  deriving FromJson, ToJson, Repr
def measured (m : Power) (x : Ballot) :=
  match m.typeOfLimit with
  | .combined => x.priorPPM+x.newPPM
  | .aggregateForThisIssuer => x.ownPriorUnderSectionPPM+x.newPPM
  | .individual => x.newPPM
def withinWindow (m : Power) (d : Date) :=
  d.valid && civilDay d ≥ civilDay m.earliestBallotHere &&
    !m.lastApprovalHere.any (fun y => civilDay d > civilDay y)
def authority (m : Power) (x : Ballot) :=
  x.issuer == m.issuer && x.newPPM > 0 && x.newPPM % 1250 == 0 && measured m x ≤ m.maxPPM &&
  x.conformsApartFromCap && x.purposesMeetGrant && (!m.disallowedAfter103350b || !x.alreadyImposed103350b) &&
  (m.requiredSpecial.getD x.specific == x.specific) && x.approvedLocallyIncludingBoardAndQualifiedBallots &&
  (!m.twoThirds || superVote x.directors) && (!m.repealsMeasureH || x.repealsH) &&
  withinWindow m x.vote
structure Relief where
  withinGrant : Bool
  exceedsOrdinaryCap : Bool
  expresslyDisregardForLaterTesting : Bool
  deriving DecidableEq, ToJson, Repr
def relief (p : Power) (x : Ballot) : Relief :=
  let ok := authority p x
  ⟨ok,!Local.capOK (x.priorPPM+x.newPPM),ok && p.excludedFromFutureCountExpressly⟩
def grant (p : Power) := direct (fun x : Ballot => x.issuer == p.issuer)
    (fun x => (relief p x,p.statutoryPurpose))
def contingent (cutoff : Date) :=
  direct (fun x : Date × Bool => civilDay x.1 ≥ civilDay cutoff && !x.2)
    (fun _ => "Chapter repealed if required approval absent at statutory cutoff")
theorem exceeds_grant (m : Power) (x : Ballot) (too : measured m x > m.maxPPM) :
    (relief m x).withinGrant = false ∧ (relief m x).expresslyDisregardForLaterTesting = false := by
  simp [relief,authority,Nat.not_le.mpr too]
end TaxLaw.Levy
