import TaxLaw.CountyDecisionDeadline
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- Listed professions are CA public accountant, CPA, licensed broker, lawyer, or accredited/BREA/BOE appraiser.
structure BoardNomination where
  candidate : CountyEqualization.Candidate
  experienceFiledWithClerk : Bool
  qualifiedOtherCounty : Bool
  servingInOtherCaCounty : Bool
  deriving Repr, ToJson, FromJson
def coolingMonths (c : CountyEqualization.Candidate) :=
  if c.appointmentYear<2022 then 36 else CountyEqualization.ethicsPeriod c
def passedCooling (c : CountyEqualization.Candidate) :=
  let m := coolingMonths c
  m≥12 && m≤36 && c.sinceAssessorEmploymentMonths.all (·≥m)
def specialNominee (x : BoardNomination) :=
  let c := x.candidate
  (c.listedCaProfessionMonths≥60 || c.supervisorSupportsKnowledge) && x.experienceFiledWithClerk &&
    passedCooling c && !c.disqualifyingInterest
def boardNominationRows (src : String) (x : BoardNomination) : Plan RegionalEffect :=
  let c := x.candidate
  let small := c.financePopulation < 200000
  let primary := c.listedCaProfessionMonths≥60
  let eligible := CountyEqualization.know c
  let row := regionalRow (decide small == (src == "1624"))
  let filing := row "File qualifying experience with board clerk." ++
    parcelTest (decide small == (src == "1624") && x.experienceFiledWithClerk)
  let population := row "Use Finance population estimates under Government Code 13073.5."
  match src with
  | "1624" => ⟨src,[regionalRow (small && eligible) "Meets nomination experience test.",
     parcelTest (small && primary),parcelTest (small && c.supervisorSupportsKnowledge),
     filing,parcelTest small,population]⟩
  | "1624.05" => ⟨src,[regionalRow (!small && eligible) "Meets nomination experience test." ++ parcelTest (!small && primary),
     parcelTest (!small && c.currentMember),parcelTest (!small && c.losAngeles && c.caRealEstateMonths≥60),
     filing,parcelTest (!small),population]⟩
  | _ =>
    let la := c.losAngeles && c.appointmentYear≥2022 && c.appointmentYear<2028
    ⟨src,[regionalRow (passedCooling c) "Clears prior assessor-office employment restriction.",
      regionalRow la "LA supervisors may reduce 36 months by resolution to at least 12." ++
        seek (la && (coolingMonths c < 12 || coolingMonths c > 36)) "Check lawful reduction.",
      startsOn c.losAngeles ⟨2028,1,1⟩ ++ regionalRow (c.losAngeles && c.appointmentYear≥2028) "Three years required."]⟩
def localCandidate : BoardNomination :=
  ⟨{CountyEqualization.member 200000 with
      losAngeles := true, caRealEstateMonths := 60,
      sinceAssessorEmploymentMonths := some 12, localReductionMonths := some 12},true,true,true⟩
theorem employment_resolution_expires :
    passedCooling {localCandidate.candidate with appointmentYear := 2027} = true ∧
    passedCooling {localCandidate.candidate with appointmentYear := 2028} = false := by decide

inductive InsiderRole where
  | memberOrAlternate | hearingOfficer | clerkEmployee | counselAdvisingBoardOrAppearingForAssessor | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure InsiderHearing where
  role : InsiderRole
  worksInSameCountyNow : Bool
  ownApplicationOrRepresentSpouseParentChild : Bool
  otherPanelChosenByClerk : Bool
  presidingJudgeOrdered : Bool
  matchesOrderOrTransmittal : Bool
  nominees : List BoardNomination
  deriving Repr, ToJson, FromJson
def insiderRows (src : String) (x : InsiderHearing) : Plan RegionalEffect :=
  let here := x.worksInSameCountyNow && x.ownApplicationOrRepresentSpouseParentChild
  let special := here && x.role != .other
  let count := x.nominees.length == 3
  if src == "1612.7" then
    ⟨src,[regionalRow special "Notify clerk immediately at filing or decision to represent.",
      parcelTest (here && x.role == .memberOrAlternate),parcelTest (here && x.role == .hearingOfficer),
      parcelTest (here && x.role == .clerkEmployee),parcelTest (here && x.role == .counselAdvisingBoardOrAppearingForAssessor),
      regionalRow special "Special board under 1622.6 required."]⟩
  else
    let outside := special && x.otherPanelChosenByClerk
    let judge := special && !x.otherPanelChosenByClerk
    let cleared := x.nominees.all specialNominee
    let active := x.nominees.all (fun m => m.qualifiedOtherCounty && m.servingInOtherCaCounty && !m.candidate.disqualifyingInterest)
    ⟨src,[regionalRow judge "Presiding superior court judge orders appointment of three special alternates.",
      regionalRow (judge && x.presidingJudgeOrdered && count && cleared && x.matchesOrderOrTransmittal) "May hear only application named in order.",
      parcelTest (judge && count && cleared),
      regionalRow outside "Clerk elects panel of three qualified members in good standing from another California county.",
      regionalRow (outside && count && active && x.matchesOrderOrTransmittal) "May hear only application named in transmittal.",
      parcelTest (outside && count && active)]⟩

structure MemberTraining where
  newlyChosen : Bool
  termBegins : Date
  asOf : Date
  countyCourse : Bool
  boeApproval : Bool
  consultedAndCoversRequiredSubjects : Bool
  attendedFullTime : Bool
  certificateOn : Option Date
  clerkResignationNotice : Option Date
  assignedHearingStarted : Option Date
  deriving Repr, ToJson, FromJson
def trainedOn (x : MemberTraining) :=
  if (!x.countyCourse || x.boeApproval) && x.consultedAndCoversRequiredSubjects && x.attendedFullTime
    then x.certificateOn else none
def trainingResignation (x : MemberTraining) : Option Date := do
  guard (x.newlyChosen && x.termBegins.year≥2001)
  let notice ← x.clerkResignationNotice
  guard (notice.stamp > (Procedure.months x.termBegins 12).stamp)
  let endDate := California.Statute.plusDays 60 notice
  guard (x.asOf.stamp>endDate.stamp && !(trainedOn x).any (fun d => d.stamp≤endDate.stamp))
  return California.Statute.plusDays 1 endDate
def trainingMemberRows (src : String) (x : MemberTraining) : Plan RegionalEffect :=
  let new := x.newlyChosen && x.termBegins.year≥2001
  let start := Procedure.months x.termBegins 12
  let done := trainedOn x
  let missed := new && x.asOf.stamp>start.stamp && !done.any (fun d => d.stamp≤start.stamp)
  let fired := trainingResignation x
  if src == "1624.01" then
    ⟨src,[regionalRow new "Train before term or as soon as reasonably possible within first year." ++ dueOn new start,
      deadlineOptionRow missed (x.clerkResignationNotice.map (California.Statute.plusDays 60)) ++
      regionalRow fired.isSome "Resigned by operation of law." ++
      regionalRow (fired.any (fun d => x.assignedHearingStarted.any (fun a => a.stamp<d.stamp))) "May finish assigned hearing already started."]⟩
  else
    ⟨src,[regionalRow new "Cover assessments, hearings and legal developments with assessor and local taxpayer consultation." ++
      regionalRow new (if x.countyCourse then "County consults BOE and obtains approval." else "BOE consults supervisors and appeals administrators and teaches regionally.") ++
      parcelTest (new && done.any (fun d => d.stamp≤x.asOf.stamp)),
      regionalAmount (new && !x.countyCourse) 0]⟩
def noticeToMember : MemberTraining :=
  ⟨true,⟨2023,9,4⟩,⟨2024,12,10⟩,false,false,true,true,none,some ⟨2024,10,1⟩,some ⟨2024,11,30⟩⟩
theorem last_training_day :
    trainingResignation {noticeToMember with certificateOn := some ⟨2024,11,30⟩} = none ∧
    trainingResignation {noticeToMember with certificateOn := some ⟨2024,12,1⟩} = some ⟨2024,12,1⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
