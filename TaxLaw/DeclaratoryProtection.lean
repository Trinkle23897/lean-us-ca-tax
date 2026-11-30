import TaxLaw.MarketEntries
import TaxLaw.Declaratory

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive DeclaratoryTopic where
  | charitable | foundation | operating | cooperative | otherExempt | employee | safeHarbor | plan401 | plan403 | gift | bond | installmentElection | installmentDefault
  deriving Repr, DecidableEq, ToJson, FromJson

inductive StatusCourt where
  | tax | dc | claims
  deriving Repr, DecidableEq, ToJson, FromJson

structure DeclaratoryFacts where
  filing : Proceedings.Pleading
  issue : DeclaratoryTopic
  court : StatusCourt := .tax
  -- Denial under §7428(c), final if entered by the Tax Court.
  revoked170c2AndQualifyingAdverseDecision : Bool := false
  publishedOn : Option California.Date := none
  firstCourtDenial : Option California.Date := none
  individualOrJointPair : Bool := true
  responsibleForRevocation : Bool := false
  qualifyingOrganizationDonorNoChallenge : Bool := false
  contributions : List (California.Date × Nat) := []
  changedToEmployee : Bool := false
  smallCaseChosenAndConcurred : Bool := false
  amountEachQuarter : List Nat := []
  notice6166 : Option California.Date := none
  finallyDecided : Option California.Date := none
  deriving Repr, ToJson, FromJson
def categoryOfCase : DeclaratoryTopic → Proceedings.Controversy
  | .employee | .safeHarbor => .employees
  | .plan401 | .plan403 => .plan
  | .gift => .gift
  | .bond => .issuer
  | .installmentElection | .installmentDefault => .installments
  | _ => .exemptStatus
def protectedContributions (x : DeclaratoryFacts) : Nat :=
  let donations := x.contributions.filter (fun (d,_) =>
    x.publishedOn.any (fun t => t.stamp ≤ d.stamp) &&
    x.firstCourtDenial.any (fun t => d.stamp ≤ t.stamp))
  let total := (donations.map Prod.snd).sum
  if !x.revoked170c2AndQualifyingAdverseDecision then 0
  else if x.individualOrJointPair then (if x.responsibleForRevocation then 0 else min 1000 total)
  else if x.qualifyingOrganizationDonorNoChallenge then total else 0
structure DeclaratoryResult where
  screen : Proceedings.CourtScreen
  contributionDollarsProtected : Nat
  disregardEmployeeChange : Bool
  simplifiedFinalLimitedPrecedent : Bool
  estateSuitLimitPausedThrough : Option California.Date
  estateSuitStillPending : Bool
  deriving Repr, DecidableEq, ToJson
def declareRights (x : DeclaratoryFacts) : Option DeclaratoryResult := do
  let q := x.filing
  guard (categoryOfCase x.issue == q.subject && (x.court == .tax || q.subject == .exemptStatus))
  let s ← (Proceedings.filing q).toOption
  let active := s.clearOfTheseObstacles
  let protect := active && q.subject == .exemptStatus
  let worker := active && q.subject == .employees
  let estate := q.subject == .installments
  let last := if estate then x.notice6166.map (fun d =>
    Procedure.later (California.Statute.plusDays 90 d) (if active then x.finallyDecided else none))
    else none
  return ⟨s,if protect then protectedContributions x else 0,worker && x.changedToEmployee,
    worker && x.smallCaseChosenAndConcurred && !x.amountEachQuarter.isEmpty && x.amountEachQuarter.all (· ≤ 50000),
    last,estate && active && x.finallyDecided.isNone⟩
def litigant (topic : DeclaratoryTopic) (p : Proceedings.Party) : DeclaratoryFacts :=
  {filing := Proceedings.judicial (categoryOfCase topic) p 90,issue := topic}
def contestedGift : DeclaratoryFacts :=
  { litigant .charitable .organization with
    revoked170c2AndQualifyingAdverseDecision := true,publishedOn := some ⟨2025,9,1⟩,
    firstCourtDenial := some ⟨2025,12,1⟩,contributions := [(⟨2025,10,1⟩,700),(⟨2025,12,1⟩,500)]}
def employmentHearing : DeclaratoryFacts :=
  {litigant .employee .serviceRecipient with amountEachQuarter := [20000,50000],smallCaseChosenAndConcurred := true}
theorem denial_window_aggregates_spouses :
    ((declareRights contestedGift).map (·.contributionDollarsProtected)) = some 1000 ∧
    protectedContributions {contestedGift with responsibleForRevocation := true} = 0 :=
  by decide +kernel
theorem small_employment_each_quarter :
    (declareRights employmentHearing).any (·.simplifiedFinalLimitedPrecedent) = true ∧
    (declareRights {employmentHearing with amountEachQuarter := [0,50001]}).any (·.simplifiedFinalLimitedPrecedent) = false :=
  by decide +kernel

def organizationPetitionRows (x : DeclaratoryFacts) : TradeRows :=
  let q := x.filing
  let t := declareRights x
  let ok (b : Bool) := traceIf b "Applies"
  let issued := !q.failureToDetermine
  let enough := t.any (fun z => !z.screen.exhaustionObstacleHere)
  let timely := t.any (fun z => !z.screen.mailWindowPassed)
  let eligible := t.any (fun z => z.screen.clearOfTheseObstacles)
  let party := Proceedings.eligibleParty q
  let topic (i : DeclaratoryTopic) := x.issue == i
  let bad := x.revoked170c2AndQualifyingAdverseDecision
  let protect (b : Bool) := valueIf b ((t.map (·.contributionDollarsProtected)).getD 0 : Nat)
  let day (d : Option California.Date) := dateIf d.isSome (d.getD q.day)

  [[ok q.actualCoveredControversy],
   [ok issued],
   [ok (topic .charitable)],
   [ok (topic .foundation)],
   [ok (topic .operating)],
   [ok (topic .cooperative)],
   [ok (topic .otherExempt)],
   [ok (!issued)],
   [traceIf eligible "Tax Court, DC District or Federal Claims declaratory judgment"],
   [ok party],
   [ok enough],
   [ok timely],
   [ok q.automaticRevocation6033j],
   [ok bad],
   [ok bad],
   [ok (bad && timely)],
   [ok bad],
   [ok (bad && x.court == .tax)],
   [ok (bad && x.court == .dc)],
   [ok (bad && x.court == .claims)],
   [ok bad],
   [day x.publishedOn, day x.firstCourtDenial],
   [protect bad],
   [protect (bad && x.individualOrJointPair)],
   [protect (bad && x.qualifyingOrganizationDonorNoChallenge)],
   [ok x.responsibleForRevocation],
   [traceIf (x.court == .dc) "Nationwide subpoena"]]

def workerPetitionRows (x : DeclaratoryFacts) : TradeRows :=
  let q := x.filing
  let t := declareRights x
  let ok (b : Bool) := traceIf b "Applies"
  let timely := t.any (fun z => !z.screen.mailWindowPassed)
  let eligible := t.any (fun z => z.screen.clearOfTheseObstacles)
  let party := Proceedings.eligibleParty q
  let topic (i : DeclaratoryTopic) := x.issue == i

  [[ok q.actualCoveredControversy],
   [ok (topic .employee)],
   [ok (topic .safeHarbor)],
   [traceIf eligible "Status, relief and correct employment tax"],
   [ok party],
   [ok timely],
   [ok (t.any (·.disregardEmployeeChange))],
   [traceIf (t.any (·.simplifiedFinalLimitedPrecedent)) "Small case. No review. Precedent exception for same petitioner and determinations."],
   [traceIf (t.any (·.simplifiedFinalLimitedPrecedent)) "Small case. No review. Precedent exception for same petitioner and determinations."],
   [checkIf eligible "§7463"],
   [checkIf eligible "Apply deficiency procedure principles"],
   [checkIf eligible "§7430"],
   [checkIf eligible "Subtitle C"]]

def retirementPetitionRows (x : DeclaratoryFacts) : TradeRows :=
  let q := x.filing
  let t := declareRights x
  let ok (b : Bool) := traceIf b "Applies"
  let issued := !q.failureToDetermine
  let enough := t.any (fun z => !z.screen.exhaustionObstacleHere)
  let timely := t.any (fun z => !z.screen.mailWindowPassed)
  let eligible := t.any (fun z => z.screen.clearOfTheseObstacles)
  let party := Proceedings.eligibleParty q
  let topic (i : DeclaratoryTopic) := x.issue == i

  [[ok q.actualCoveredControversy],
   [ok issued],
   [ok (!issued)],
   [ok (!issued && q.initialPlanOrAmendmentOrTermination)],
   [ok (!issued && q.initialPlanOrAmendmentOrTermination)],
   [ok eligible],
   [ok party],
   [ok (!q.courtSatisfiedOfPlanNotice)],
   [ok enough],
   [ok q.planAndRequiredAmendmentInEffectBeforeFiling],
   [ok timely],
   [ok (q.subject == .plan)],
   [ok (topic .plan401)],
   [ok (topic .plan403)],
   [checkIf eligible "PBGC intervention"]]

def giftPetitionRows (x : DeclaratoryFacts) : TradeRows :=
  let q := x.filing
  let t := declareRights x
  let ok (b : Bool) := traceIf b "Applies"
  let enough := t.any (fun z => !z.screen.exhaustionObstacleHere)
  let timely := t.any (fun z => !z.screen.mailWindowPassed)
  let eligible := t.any (fun z => z.screen.clearOfTheseObstacles)
  let party := Proceedings.eligibleParty q

  [[ok eligible],
   [ok party],
   [ok enough],
   [ok timely]]

def interestPetitionRows (x : DeclaratoryFacts) : TradeRows :=
  let q := x.filing
  let t := declareRights x
  let ok (b : Bool) := traceIf b "Applies"
  let issued := !q.failureToDetermine
  let enough := t.any (fun z => !z.screen.exhaustionObstacleHere)
  let timely := t.any (fun z => !z.screen.mailWindowPassed)
  let eligible := t.any (fun z => z.screen.clearOfTheseObstacles)
  let party := Proceedings.eligibleParty q

  [[ok q.actualCoveredControversy],
   [ok issued],
   [ok (!issued)],
   [ok eligible],
   [ok party],
   [ok enough],
   [ok timely]]

def estatePaymentPetitionRows (x : DeclaratoryFacts) : TradeRows :=
  let q := x.filing
  let t := declareRights x
  let ok (b : Bool) := traceIf b "Applies"
  let enough := t.any (fun z => !z.screen.exhaustionObstacleHere)
  let timely := t.any (fun z => !z.screen.mailWindowPassed)
  let eligible := t.any (fun z => z.screen.clearOfTheseObstacles)
  let party := Proceedings.eligibleParty q
  let topic (i : DeclaratoryTopic) := x.issue == i
  let day (d : Option California.Date) := dateIf d.isSome (d.getD q.day)

  [[ok q.actualCoveredControversy],
   [ok (topic .installmentElection)],
   [ok (topic .installmentDefault)],
   [ok eligible],
   [ok party],
   [ok (q.filedBy == .executor)],
   [ok (q.filedBy == .obligated6166 && q.allOtherObligorsJoined)],
   [ok enough],
   [ok timely],
   [day (t.bind (·.estateSuitLimitPausedThrough)), traceIf (t.any (·.estateSuitStillPending)) "Await finality"]]

def statusPleadingsCalcRule (k : String) (x : DeclaratoryFacts) : Option (Resolution DeclaratoryResult) := do
  guard (["US:7428","US:7436","US:7476","US:7477","US:7478","US:7479"].contains k)
  let r ← declareRights x
  return .onlyWhen true r r

theorem statusPleadingsCalc_exact (k : String) (x : DeclaratoryFacts) (r : DeclaratoryResult) :
    resolve (statusPleadingsCalcRule k) x = some r ↔ permits (statusPleadingsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive StatusPleadingsQuestion where
  | organizationPetition (facts : DeclaratoryFacts)
  | workerPetition (facts : DeclaratoryFacts)
  | retirementPetition (facts : DeclaratoryFacts)
  | giftPetition (facts : DeclaratoryFacts)
  | interestPetition (facts : DeclaratoryFacts)
  | estatePaymentPetition (facts : DeclaratoryFacts)
  deriving Repr, ToJson, FromJson

def statusPleadingsPlan : StatusPleadingsQuestion → Plan TradeEffect
  | .organizationPetition x => ⟨"US:7428",organizationPetitionRows x⟩
  | .workerPetition x => ⟨"US:7436",workerPetitionRows x⟩
  | .retirementPetition x => ⟨"US:7476",retirementPetitionRows x⟩
  | .giftPetition x => ⟨"US:7477",giftPetitionRows x⟩
  | .interestPetition x => ⟨"US:7478",interestPetitionRows x⟩
  | .estatePaymentPetition x => ⟨"US:7479",estatePaymentPetitionRows x⟩

abbrev statusPleadingsRule := readPlan statusPleadingsPlan
theorem statusPleadings_cases (k : String) (x : StatusPleadingsQuestion) (v : Judgments TradeEffect) :
    resolve (statusPleadingsRule k) x = some v ↔ permits (statusPleadingsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
