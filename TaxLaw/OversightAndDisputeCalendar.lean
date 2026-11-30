import TaxLaw.MarketEntries
import TaxLaw.RedemptionPlan
import TaxLaw.StatutoryAuthority

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive BoardSeat where
  | appointed | secretary | commissioner | employee | representative
  deriving Repr, DecidableEq, ToJson, FromJson

inductive BoardPower where
  | strategy | operations | leadership | budget | treatment | policy | enforcement | procurement | personnel
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SkillSubject where
  | largeService | customers | taxLaw | technology | organization | taxpayers | smallBusiness
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ResponsibleOfficer where
  | commissioner | counsel | advocate | localAdvocate | inspector | appeals | chiefInformation
  deriving Repr, DecidableEq, ToJson, FromJson

open California (Date)
structure BoardAction where
  seat : BoardSeat
  issue : BoardPower
  presentCount : Nat
  voting : Nat
  approve : Nat
  chair : Bool := false
  otherFederalEmployment : Bool := false
  earlierFullTerms : Nat := 0
  initialStaggeredTerm : Option Nat := none
  vacancyRemainderMonths : Option Nat := none
  qualifications : List SkillSubject := []
  otherMembersExpertise : List SkillSubject := []
  nominationWaiver : Bool := false
  insideOfficeScope : Bool := false
  reportFailure : Bool := false
  deriving Repr, ToJson, FromJson
def boardExternal (x : BoardAction) := x.seat == .appointed
def boardWorker (x : BoardAction) := x.seat == .employee || x.seat == .representative
def boardNominated (x : BoardAction) := boardExternal x || boardWorker x
def boardChair (x : BoardAction) := x.chair && boardExternal x
def payBoard (x : BoardAction) :=
  if x.otherFederalEmployment then 0 else if boardChair x then 50000
  else if boardExternal x || x.seat == .representative then 30000 else 0
def proposedTerm (x : BoardAction) : Option Nat := do
  let n := x.vacancyRemainderMonths.getD (12*x.initialStaggeredTerm.getD 5)
  guard (boardNominated x && 0 < n && n ≤ 60 && (n < 60 || x.earlierFullTerms < 2))
  guard (x.initialStaggeredTerm.all (fun m => boardExternal x && 3 ≤ m && m ≤ 5) &&
    (!boardExternal x || (!x.otherFederalEmployment && !x.qualifications.isEmpty)))
  return n
def boardArea (x : BoardAction) :=
  [BoardPower.strategy,.operations,.leadership,.budget,.treatment].contains x.issue
def actionVotes (x : BoardAction) :=
  5 ≤ x.presentCount && x.presentCount ≤ 9 && x.approve ≤ x.voting && x.voting ≤ x.presentCount &&
    2*x.approve > x.voting
def agencyMeeting : BoardAction :=
  {seat := .appointed,issue := .budget, presentCount := 5,voting := 3,approve := 2,
   chair := true,qualifications := [.taxLaw,.technology]}

structure OfficerDuty where
  office : ResponsibleOfficer
  event : Date
  naturalPerson : Bool := true
  adjustedGross : Int := 0
  groupReceipts : Nat := 0
  taxpayerRequested : Bool := false
  notice6212 : Bool := false
  refused : Bool := false
  frivolous : Bool := false
  conference : Option Date := none
  electLater : Bool := false
  priorIRSWithinTwoYears : Bool := false
  promiseFiveYears : Bool := false
  expertise : Bool := false
  recommendation : Option Date := none
  directive : Option Date := none
  changedByDeputy : Option Date := none
  appealed : Option Date := none
  seriousMisconduct : Bool := false
  policyOnly : Bool := false
  adviceOrLitigation : Bool := false
  withholdingPowerNotified : Bool := false
  deriving Repr,ToJson,FromJson

def commissionerTermEnd (d : Date) : Option Date := do
  guard (d.valid && d.stamp ≥ 19971113)
  let completed := d.year-1997-(if d.month*100+d.day < 1113 then 1 else 0)
  return ⟨2002+completed/5*5,11,12⟩
def canInspectAppeal (x : OfficerDuty) : Bool :=
  if x.naturalPerson then x.adjustedGross ≤ 400000 else x.groupReceipts ≤ 5000000
def accessBy (x : OfficerDuty) : Option Date := do
  let c ← x.conference
  guard (c.valid && x.taxpayerRequested && canInspectAppeal x)
  return if x.electLater then c else (List.range 10).foldl (fun d _ => OwnerRedemption.dayBefore d) c
def explainRefusal (x : OfficerDuty) :=
  x.taxpayerRequested && x.notice6212 && x.refused && !x.frivolous
structure AgencyCalendar where
  ends : Option Date
  effectiveEarliest : Option Date
  advocateEligible : Bool
  recommendationDue : Option Date
  directiveDue : Option Date
  protestBy : Option Date
  replyDue : Option Date
  denialExplanation : Bool
  fileDue : Option Date
  deriving Repr,DecidableEq,ToJson
def agencyCalendar (x : OfficerDuty) : AgencyCalendar :=
  let within := California.Statute.plusDays 90
  ⟨commissionerTermEnd x.event,
   if x.withholdingPowerNotified then some (California.Statute.plusDays 30 x.event) else none,
   x.expertise && !x.priorIRSWithinTwoYears && x.promiseFiveYears,
   x.recommendation.map (fun d => Procedure.months d 3),x.directive.map within,
   x.changedByDeputy.map within,x.appealed.map within,explainRefusal x,accessBy x⟩
def fileDispute : OfficerDuty :=
  {office := .appeals,event := ⟨2025,1,21⟩,adjustedGross := 400000,
   taxpayerRequested := true,conference := some ⟨2025,3,9⟩}
inductive AdministrationSchedule where
  | decision (authorized approved : Bool) (appointmentMonths : Option Nat) (payAnnual : Nat)
  | calendar (dates : AgencyCalendar)
  deriving Repr,DecidableEq,ToJson
def oversightVoteValue (x : BoardAction) : AdministrationSchedule :=
  .decision (boardArea x) (boardArea x && actionVotes x) (proposedTerm x) (payBoard x)

def commissionerDutiesValue (x : OfficerDuty) : AdministrationSchedule :=
  .calendar (agencyCalendar x)

theorem conference_access_boundary :
    accessBy fileDispute = some ⟨2025,2,27⟩ ∧
    accessBy {fileDispute with adjustedGross := 400001} = none := by decide +kernel
theorem abstentions_dont_vote :
    actionVotes agencyMeeting ∧ !actionVotes {agencyMeeting with voting := 4} := by decide +kernel
def oversightVoteRows (x : BoardAction) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let ext := boardExternal x
  let worker := boardWorker x
  let nominated := boardNominated x
  let skill (s : SkillSubject) := ok (ext && x.qualifications.contains s)
  let expertise := (x.qualifications ++ x.otherMembersExpertise).eraseDups
  let authority := boardArea x
  let power (s : BoardPower) := ok (x.issue == s)
  let chair := boardChair x
  let salary := payBoard x

  List.flatten
    [[[countIf true 9],
      [countIf true 9],
      [countIf ext 6],
      [ok (x.seat == .secretary)],
      [ok (x.seat == .commissioner)],
      [ok worker],
      [ok (ext && !x.qualifications.isEmpty)],
      [skill .largeService],
      [skill .customers],
      [skill .taxLaw],
      [skill .technology],
      [skill .organization],
      [skill .taxpayers],
      [skill .smallBusiness],
      [ok (expertise.length == 7)],
      [num (proposedTerm x)],
      [countIf (x.initialStaggeredTerm == some 3) 2],
      [countIf (x.initialStaggeredTerm == some 4) 2],
      [countIf (x.initialStaggeredTerm == some 5) 2],
      [countIf nominated x.earlierFullTerms],
      [num x.vacancyRemainderMonths]],
     List.replicate 3 [traceIf nominated "Apply disclosure and post-service obligations"],
     List.replicate 4 [checkIf (nominated && !x.insideOfficeScope) "Outside representation restrictions"],
     List.replicate 3 [checkIf nominated "Verify §203 compensation exception"],
     [[ok (worker && x.nominationWaiver)],
      [ok (actionVotes x)],
      [traceIf nominated "President may remove"],
      [traceIf (!nominated) "Ends with underlying office"],
      [ok (nominated && x.insideOfficeScope)]],
     List.replicate 4 [traceIf nominated "Preserve independent immunities and remedies"],
     List.replicate 3 [ok authority],
     [[ok (!authority)],
      [power .policy],
      [power .enforcement],
      [power .procurement],
      [power .personnel],
      [ok authority]],
     List.replicate 3 [power .strategy],
     List.replicate 4 [power .operations],
     List.replicate 4 [power .leadership],
     List.replicate 4 [power .budget],
     [[power .treatment],
      [power .budget],
      [val (salary > 0) salary],
      [ok ext],
      [ok (worker && salary > 0)],
      [val (!chair) salary],
      [val chair salary],
      [traceIf true "Allow travel and report expenses"],
      [traceIf true "Allow travel and report expenses"]],
     List.replicate 3 [ok chair],
     [[countIf chair 2]],
     List.replicate 5 [traceIf chair "Chair acts subject to majority vote"],
     [[countIf true 4],
      [traceIf true "Annual executive and congressional report"],
      [ok x.reportFailure]]]

def commissionerDutiesRows (x : OfficerDuty) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let z := agencyCalendar x
  let small := canInspectAppeal x
  let com := x.office == .commissioner
  let counsel := x.office == .counsel
  let adv := x.office == .advocate
  let own := x.office == .localAdvocate
  let ig := x.office == .inspector
  let appeals := x.office == .appeals
  let cio := x.office == .chiefInformation

  List.flatten
    [[[ok com],
      [day z.ends],
      [day z.ends]],
     List.replicate 5 [ok com],
     [[day z.effectiveEarliest],
      [ok com],
      [traceIf true "Information"],
      [traceIf true "Quality service"],
      [traceIf true "Correct tax only"],
      [traceIf true "Challenge and hearing"],
      [traceIf true "Independent appeal"],
      [traceIf true "Finality"],
      [traceIf true "Privacy"],
      [traceIf true "Confidentiality"],
      [traceIf true "Representation"],
      [traceIf true "Fair and just system"],
      [ok com]],
     List.replicate 7 [ok counsel],
     [[day z.effectiveEarliest],
      [traceIf (counsel && !x.adviceOrLitigation) "Commissioner"]],
     List.replicate 3 [traceIf (counsel && x.adviceOrLitigation && !x.policyOnly) "Dual reporting"],
     [[traceIf (counsel && x.policyOnly) "General Counsel"],
      [traceIf counsel "Escalate disagreements to Secretary"],
      [ok counsel]],
     List.replicate 3 [ok adv],
     List.replicate 3 [ok (adv && x.expertise)],
     [[ok (adv && z.advocateEligible)]],
     List.replicate 5 [ok adv],
     [[dateIf adv ⟨x.event.year,6,30⟩],
      [dateIf adv ⟨x.event.year,12,31⟩],
      [traceIf adv "Annual report to Congress"],
      [traceIf adv "Annual report to Congress"],
      [countIf adv 10]],
     List.replicate 7 [traceIf adv "Annual report to Congress"],
     [[countIf adv 10]],
     List.replicate 4 [traceIf adv "Annual report to Congress"],
     List.replicate 6 [ok adv],
     [[countIf adv 1]],
     List.replicate 3 [ok adv],
     [[day z.recommendationDue]],
     List.replicate 6 [ok own],
     [[day z.directiveDue],
      [day z.directiveDue],
      [day z.protestBy, day z.replyDue]],
     List.replicate 15 [traceIf ig "Include in one semiannual report each year"],
     List.replicate 3 [traceIf ig "Each semiannual report"],
     List.replicate 3 [ok (ig && x.seriousMisconduct)],
     List.replicate 3 [ok ig],
     [[dateIf ig ⟨2010,12,31⟩]],
     List.replicate 3 [ok appeals],
     List.replicate 4 [ok (appeals && x.expertise)],
     List.replicate 5 [ok appeals],
     List.replicate 3 [ok z.denialExplanation],
     [[ok com],
      [ok com],
      [ok (x.refused && x.frivolous)],
      [ok appeals],
      [ok appeals],
      [day z.fileDue],
      [day (if x.electLater then z.fileDue else none)],
      [ok small],
      [ok small],
      [valueIf (small && x.naturalPerson) x.adjustedGross],
      [val (small && !x.naturalPerson) x.groupReceipts],
      [val (small && !x.naturalPerson) x.groupReceipts]],
     List.replicate 10 [ok cio],
     List.replicate 7 [traceIf cio "Multiyear technology plan with annual review"],
     List.replicate 4 [ok cio],
     [[checkIf cio "Secretary may except certain Chief Counsel matters"]]]

inductive AgencyDutiesQuestion where
  | oversightVote (facts : BoardAction)
  | commissionerDuties (facts : OfficerDuty)
  deriving Repr, ToJson, FromJson

def agencyDutiesPlan : AgencyDutiesQuestion → Plan TradeEffect
  | .oversightVote x => ⟨"US:7802",oversightVoteRows x⟩
  | .commissionerDuties x => ⟨"US:7803",commissionerDutiesRows x⟩

abbrev agencyDutiesRule := readPlan agencyDutiesPlan
theorem agencyDuties_cases (k : String) (x : AgencyDutiesQuestion) (v : Judgments TradeEffect) :
    resolve (agencyDutiesRule k) x = some v ↔ permits (agencyDutiesRule k) x v :=
  prescribed_effect _ _ _

def agencyDutiesAnswer (x : AgencyDutiesQuestion) :=
  some (match x with
    | .oversightVote q => oversightVoteValue q
    | .commissionerDuties q => commissionerDutiesValue q)

def agencyDutiesCalcRule (k : String) (x : AgencyDutiesQuestion) : Option (Resolution AdministrationSchedule) := do
  let ok : Bool := match x with
    | .oversightVote _ => k == "US:7802"
    | .commissionerDuties _ => k == "US:7803"
  guard ok
  let r ← agencyDutiesAnswer x
  return .onlyWhen true r r

theorem agencyDutiesCalc_exact (k : String) (x : AgencyDutiesQuestion) (r : AdministrationSchedule) :
    resolve (agencyDutiesCalcRule k) x = some r ↔ permits (agencyDutiesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
