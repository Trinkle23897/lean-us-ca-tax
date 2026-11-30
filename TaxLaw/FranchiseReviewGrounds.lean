import TaxLaw.FranchiseRightsAdministration
import TaxLaw.AssessmentPriorities

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure FrivolousGround where
  treasuryListedPosition : Bool
  boardListedPosition : Bool
  treasuryFindsIntentToImpedeFederalIncomeTax : Bool
  boardFindsIntentToImpedePart10Or102Or11 : Bool
  deriving Repr, ToJson, FromJson
def coveredPosition (g : FrivolousGround) := g.treasuryListedPosition || g.boardListedPosition
def delayingPosition (g : FrivolousGround) :=
  g.treasuryFindsIntentToImpedeFederalIncomeTax || g.boardFindsIntentToImpedePart10Or102Or11
def frivolousBasis (g : FrivolousGround) := coveredPosition g || delayingPosition g
inductive FilingType where
  | purportedReturn | protest19041 | hearing19044 | installments19008
  | compromise19443 | advocate21004 | preLevyReview210155 | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure ContestedFiling where
  kind : FilingType
  requiredUnderPart102 : Bool
  coveredTax : Bool
  insufficientToJudge : Bool
  faciallySubstantiallyIncorrect : Bool
  grounds : FrivolousGround
  ftbSpecifiedSubmissionNotice : Option Date
  withdrawal : Option Date
  againstEquityAndGoodConscience : Bool
  promotesCompliance : Bool
  promotesAdministration : Bool
  chiefCounselActedPersonally : Bool
  rescindedCents : Nat
  deriving Repr, ToJson, FromJson
def coveredApplication (q : ContestedFiling) :=
  [FilingType.installments19008,.compromise19443,.advocate21004,.preLevyReview210155].contains q.kind
def specifiedSubmission (q : ContestedFiling) :=
  q.kind == .protest19041 || q.kind == .hearing19044 || coveredApplication q
def withdrawalDays (q : ContestedFiling) : Option Nat := do
  let n ← q.ftbSpecifiedSubmissionNotice
  let w ← q.withdrawal
  guard (n.valid && w.valid && n.stamp ≤ w.stamp)
  return civilDay w - civilDay n
def rescissionAvailable (q : ContestedFiling) :=
  q.againstEquityAndGoodConscience && q.promotesCompliance && q.promotesAdministration
def grossFrivolousCents (q : ContestedFiling) :=
  if q.coveredTax && (q.kind != .purportedReturn || q.requiredUnderPart102) then
    100 * Preparers.frivolousFee
      ⟨q.kind == .purportedReturn,q.insufficientToJudge || q.faciallySubstantiallyIncorrect,
       specifiedSubmission q,frivolousBasis q.grounds,withdrawalDays q,0⟩
  else 0
def sustainedPenalty (q : ContestedFiling) : Option Nat := do
  guard (!specifiedSubmission q || q.withdrawal.isNone || q.ftbSpecifiedSubmissionNotice.isNone ||
           (withdrawalDays q).isSome)
  let total := grossFrivolousCents q
  guard (q.rescindedCents == 0 || (rescissionAvailable q && q.chiefCounselActedPersonally &&
           q.rescindedCents ≤ total))
  return total-q.rescindedCents

def filingPenaltyRows (src : String) (q : ContestedFiling) : Plan Effect :=
  let amount := sustainedPenalty q
  let g := q.grounds
  let listed (kind : FilingType) := directRow (q.kind == kind) "Specified California submission."
  ⟨src,[
    [clause (amount.any (· > 0)) False (.instruction "Impose modified IRC §6702 penalty."),
     clause amount.isSome False (.cents (amount.getD 0)),
     clause amount.isNone False (.review "Check notice and withdrawal dates or authority and amount of rescission.")],
    directRow (q.requiredUnderPart102 && q.kind == .purportedReturn) "Apply to the return required under Part 10.2.",
    directRow true "Apply California substitutions to IRC §6702.",
    directRow q.coveredTax "Covered tax imposed under Part 10, 10.2 or 11.",
    directRow g.boardListedPosition "FTB designation extends the frivolous-position test.",
    directRow (delayingPosition g) "Proper authority finds an intent to delay or impede administration of a covered tax.",
    directRow (coveredPosition g) "Position identified by Treasury under IRC §6702(c) or by the FTB.",
    directRow (specifiedSubmission q && (withdrawalDays q).any (· ≤ 30)) "Timely withdrawal avoids the submission penalty.",
    directRow (specifiedSubmission q) "Use the California specified-submission list.",
    listed .protest19041,listed .hearing19044,
    directRow (coveredApplication q) "Application enumerated in (c)(2)(C).",
    listed .installments19008,listed .compromise19443,listed .advocate21004,listed .preLevyReview210155,
    directRow true "FTB shall prescribe and periodically revise the list identified by Treasury or the FTB.",
    directRow true "The Government Code §11340 ff. process does not apply to FTB standards, notices or rules under (d)(1).",
    directRow (grossFrivolousCents q > 0 && rescissionAvailable q) "Chief Counsel may rescind part or all of the penalty.",
    directRow q.againstEquityAndGoodConscience "Imposition contrary to equity and good conscience.",
    directRow (q.promotesCompliance && q.promotesAdministration)
       "Rescission promotes compliance with Part 10.2 and Part 10 or 11 and effective administration.",
    directRow true "Only Chief Counsel may exercise the discretionary rescission power. Delegation prohibited.",
    directRow q.chiefCounselActedPersonally "Rescission determination is final against administrative or judicial review.",
    directRow (amount.any (· > 0)) "Penalty is additional to other penalties."]⟩

def challengedApplication : ContestedFiling :=
  ⟨.preLevyReview210155,true,true,true,false,⟨false,true,false,false⟩,
   some ⟨2025,9,1⟩,some ⟨2025,10,1⟩,false,false,false,false,0⟩
theorem submission_return_and_rescission :
    let delegated := {challengedApplication with
      withdrawal := none, againstEquityAndGoodConscience := true,
      promotesCompliance := true, promotesAdministration := true, rescindedCents := 100}
    sustainedPenalty challengedApplication = some 0 ∧
    sustainedPenalty {challengedApplication with kind := .purportedReturn} = some 500000 ∧
    sustainedPenalty {challengedApplication with withdrawal := some ⟨2025,10,2⟩} = some 500000 ∧
    sustainedPenalty delegated = none :=
  by decide +kernel

inductive ReviewTopic where
  | spousalDefense | appropriateness | bond | substituteAsset | installment | compromise | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ReviewIssue where
  topic : ReviewTopic
  relatedToUnpaidTaxOrLien : Bool
  previouslyRaisedAndConsidered : Bool
  meaningfulParticipation : Bool
  changedCircumstancesAffectDetermination : Bool
  portionGrounds : FrivolousGround
  ftbDisregardsThisPortion : Bool
  deriving Repr, ToJson, FromJson
def repeatedIssue (i : ReviewIssue) := i.previouslyRaisedAndConsidered && i.meaningfulParticipation
def disregardPortion (i : ReviewIssue) := frivolousBasis i.portionGrounds && i.ftbDisregardsThisPortion
-- California §21015.5(c)(4) prints (A), (B), (C) without a connective.
-- The prior adjudication test follows the paired requirements of IRC
-- §6330(c)(4)(A). §21015.5(h) operates separately on an individual portion.
def barredIssue (i : ReviewIssue) :=
  !i.changedCircumstancesAffectDetermination && (repeatedIssue i || frivolousBasis i.portionGrounds)
def canRaise (preLevy : Bool) (i : ReviewIssue) :=
  i.relatedToUnpaidTaxOrLien && !barredIssue i && !(preLevy && disregardPortion i)
def collectionAlternative (i : ReviewIssue) :=
  [ReviewTopic.bond,.substituteAsset,.installment,.compromise].contains i.topic
def reviewCriteria (reviewing preLevy : Bool) (i : ReviewIssue) : List (List (Norm Effect)) :=
  let consider := reviewing && canRaise preLevy i
  let bar := reviewing && barredIssue i
  [directRow reviewing "Obtain verification of agency compliance with applicable law and administrative procedure.",
   directRow consider "Permit this relevant issue about the unpaid tax or lien.",
   directRow (consider && i.topic == .spousalDefense) "Consider appropriate spousal defenses.",
   directRow (consider && i.topic == .appropriateness) "Allow challenge to the collection action.",
   directRow (consider && collectionAlternative i) "Consider the offered collection alternative.",
   directRow reviewing "Determine after considering verification, issues and proportionality.",
   directRow reviewing "Consider the verification obtained.",
   directRow consider "Consider this issue in the determination.",
   directRow reviewing "Balance efficient collection against unnecessary intrusion.",
   directRow bar "Issue barred under (c)(4).",
   directRow (bar && repeatedIssue i) "Previously raised and considered in administrative or judicial proceedings.",
   directRow (bar && repeatedIssue i) "Person participated meaningfully.",
   directRow (bar && frivolousBasis i.portionGrounds) "Meets modified IRC §6702(b)(2)(A)(i) or (ii).",
   directRow (reviewing && i.changedCircumstancesAffectDetermination) "Changed circumstances displace paragraph (c)(4)."]

def changedSpousalIssue : ReviewIssue :=
  ⟨.spousalDefense,true,true,true,true,⟨false,false,false,false⟩,false⟩
theorem changed_circumstances_and_disregard :
    let discarded := {changedSpousalIssue with
      portionGrounds := ⟨true,false,false,false⟩, ftbDisregardsThisPortion := true}
    canRaise true changedSpousalIssue ∧
    canRaise true {changedSpousalIssue with changedCircumstancesAffectDetermination := false} = false ∧
    canRaise true discarded = false := by decide +kernel

end TaxLaw.StateProcedureLaw
