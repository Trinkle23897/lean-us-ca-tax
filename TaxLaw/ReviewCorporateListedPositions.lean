import TaxLaw.ReviewEvidence
import TaxLaw.PreparerAssessments
import TaxLaw.BusinessDays

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (SubmissionKind)

/-- The numbered alternatives refer to the same or a similar position in
    Notice 2010-33, III. Item 46 needs separate published IRS guidance. -/
inductive AdoptedPosition where
  | filingGenerallyOptional | compensationNotIncome | notATaxpayerBecauseNotAPerson
  | noticePosition (paragraph : Nat)
  | separatelyPublishedAsFrivolous (published : Date)
  | noMatch | disputedMatch
  deriving Repr, ToJson, FromJson

def listedIn2010 (raised : Date) (reasonableBasisDetermined : Bool)
    (p : AdoptedPosition) : Option Bool := do
  if reasonableBasisDetermined then return false
  guard (raised.valid && raised.stamp > 20100407)
  match p with
  | .noMatch => return false
  | .disputedMatch => none
  | .filingGenerallyOptional | .compensationNotIncome | .notATaxpayerBecauseNotAPerson => return true
  | .noticePosition n =>
    guard (n > 0 && n < 46)
    return true
  | .separatelyPublishedAsFrivolous d =>
    guard d.valid
    return d.stamp ≤ raised.stamp

structure PositionIssue where
  position : AdoptedPosition
  secretaryDeterminedReasonableBasis : Bool
  deriving Repr, ToJson, FromJson

structure FrivolousFiling where
  /-- Partnership reports and administrative adjustment requests count as returns. -/
  filing : SubmissionKind
  submitted : Date
  basedOn : List PositionIssue
  impossibleToJudgeOrFaciallySubstantiallyWrong : Bool
  reflectsIntentToDelayOrImpede : Bool
  noticeGiven : Option Date
  withdrawal : Option Date
  legalHolidays : List Date
  reductionPromotesComplianceAndGrantedDollars : Nat
  deriving Repr, ToJson, FromJson

def isPurportedReturn (x : FrivolousFiling) :=
  x.filing == .taxReturn || x.filing == .partnershipReport

def anyIdentified (x : FrivolousFiling) : Option Bool :=
  let matchesList := x.basedOn.map (fun p => listedIn2010 x.submitted p.secretaryDeterminedReasonableBasis p.position)
  if matchesList.contains (some true) then some true
  else if matchesList.contains none then none else some false

def effectiveWithdrawal (x : FrivolousFiling) : Option Bool := do
  if isPurportedReturn x || x.filing == .absent then return false
  match x.noticeGiven,x.withdrawal with
  | some mailed,some requested =>
    guard (mailed.valid && requested.valid && x.submitted.stamp ≤ mailed.stamp &&
      mailed.stamp ≤ requested.stamp)
    let last ← Returns.following (California.Statute.plusDays 30 mailed) x.legalHolidays
    return requested.stamp ≤ last.stamp
  | _,_ => return false

def filingAssessment (x : FrivolousFiling) : Option Nat := do
  if x.filing == .absent || (isPurportedReturn x && !x.impossibleToJudgeOrFaciallySubstantiallyWrong) then
    return 0
  guard (x.submitted.valid && x.submitted.stamp > 20100407)
  if (← effectiveWithdrawal x) then return 0
  let ground ← if x.reflectsIntentToDelayOrImpede then some true else anyIdentified x
  guard (x.reductionPromotesComplianceAndGrantedDollars ≤ 5000)
  return Preparers.frivolousFee ⟨isPurportedReturn x,x.impossibleToJudgeOrFaciallySubstantiallyWrong,
    x.filing != .absent,ground,none,x.reductionPromotesComplianceAndGrantedDollars⟩

def listTerms (x : FrivolousFiling) : List (Norm Effect) :=
  let found := anyIdentified x
  let assessed := filingAssessment x
  [clause True False (.duty "Prescribe and periodically revise the list of frivolous positions."),
   clause (x.basedOn.any (·.secretaryDeterminedReasonableBasis)) False
     (.barred "Include a position the Secretary finds has a reasonable basis under section 6662(d)(2)(B)(ii)(II)."),
   clause found.isSome False (.finding "A position is on the prescribed list" (found == some true)),
   clause (effectiveWithdrawal x == some true) False (.right "Timely withdrawal avoids the specified-submission penalty."),
   clause (found.isNone || assessed.isNone) False
     (.missing "Applicable published guidance, actual position and similarity, withdrawal dates or authorized reduction."),
   clause assessed.isSome False (.cents (100*assessed.getD 0))]

def optionalFilingArgument : FrivolousFiling :=
  ⟨.levy,⟨2026,4,15⟩,[⟨.filingGenerallyOptional,false⟩],false,false,
     some ⟨2026,5,11⟩,some ⟨2026,6,10⟩,[],0⟩

def positionListReview : Rule := rule listTerms optionalFilingArgument

theorem barred_from_list (d : Date) (p : AdoptedPosition) :
    listedIn2010 d true p = some false := by rfl

theorem separate_delay_ground_and_withdrawal :
    let late := {optionalFilingArgument with withdrawal := some ⟨2026,6,11⟩}
    let reasonable := {late with basedOn := [⟨.noticePosition 1,true⟩]}
    let returned := {optionalFilingArgument with filing := .partnershipReport}
    filingAssessment optionalFilingArgument = some 0 ∧ filingAssessment late = some 5000 ∧
    filingAssessment reasonable = some 0 ∧
    filingAssessment {reasonable with reflectsIntentToDelayOrImpede := true} = some 5000 ∧
    filingAssessment returned = some 0 ∧
    filingAssessment {returned with impossibleToJudgeOrFaciallySubstantiallyWrong := true} = some 5000 ∧
    filingAssessment {late with basedOn := [⟨.disputedMatch,false⟩]} = none := by decide +kernel

end TaxLaw.ReviewCorporate
