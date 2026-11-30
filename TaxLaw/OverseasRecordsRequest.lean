import TaxLaw.TransitionTax
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
/-- The petition runs in calendar days. Suspended response days
    stop at the response, while §6501/6531 also cover appeals. -/
structure ForeignDocuments where
  ordinaryRequestsExhausted : Bool
  locatedOutsideUS : Bool
  relevantOrMaterial : Bool
  booksOrRecords : Bool
  registeredOrCertifiedLastAddress : Bool
  timeAndPlace : Bool
  insufficiencyReasons : Bool
  requestedItems : Bool
  statedConsequences : Bool
  mailed : Date
  filed : Option Date
  resumed : Option Date
  appealDaysExcludingOverlap : Nat
  asOf : Date
  answeredSubstantially : Option Date
  extraResponseDays : Nat
  districtOfResidenceOrPresence : Bool
  petitionDenied : Bool
  secretaryMotionInRelevantCivilAction : Bool
  independentCauseEstablished : Bool
  foreignPenalty : Bool
  effectiveDatesAndUnadjustedMailDeadlinesVerified : Bool
  deriving Repr, ToJson, FromJson
def afterMail (x : ForeignDocuments) (d : Date) := civilDay d-civilDay x.mailed
def responseStopped (x : ForeignDocuments) (d : Date) :=
  match x.filed with
  | none => 0
  | some a =>
    if !x.districtOfResidenceOrPresence || afterMail x a > 90 then 0
    else min (civilDay d) (civilDay (x.resumed.getD x.asOf)) - civilDay a
def activeResponseDays (x : ForeignDocuments) (d : Date) := afterMail x d-responseStopped x d
def factsOfDemand (x : ForeignDocuments) : Overseas.Demand :=
  ⟨x.locatedOutsideUS && x.relevantOrMaterial,x.ordinaryRequestsExhausted,x.registeredOrCertifiedLastAddress,
    x.timeAndPlace && x.insufficiencyReasons && x.requestedItems && x.statedConsequences,
    if x.districtOfResidenceOrPresence then x.filed.map (afterMail x) else none,
    x.answeredSubstantially.map (activeResponseDays x),decide (activeResponseDays x x.asOf ≥ 90+x.extraResponseDays),
    x.extraResponseDays,responseStopped x x.asOf+x.appealDaysExcludingOverlap,x.secretaryMotionInRelevantCivilAction,
    x.independentCauseEstablished⟩
def requestDatesComplete (x : ForeignDocuments) :=
  let since := fun (d : Date) => d.valid && x.mailed.stamp ≤ d.stamp && d.stamp ≤ x.asOf.stamp
  x.effectiveDatesAndUnadjustedMailDeadlinesVerified && x.mailed.valid && since x.asOf &&
  x.filed.all since && x.answeredSubstantially.all since && x.resumed.all (fun d =>
    since d && x.filed.any (fun a => a.stamp ≤ d.stamp)) &&
  (x.appealDaysExcludingOverlap == 0 || x.resumed.any (fun d => x.appealDaysExcludingOverlap ≤ civilDay x.asOf-civilDay d))
def responseWindow (x : ForeignDocuments) : Option (Bool × Bool × Nat × Bool) := do
  let d := factsOfDemand x
  guard (requestDatesComplete x && Overseas.validDemand d)
  let challenge := Overseas.timelyChallenge d
  return (challenge,Overseas.complied d,if challenge then d.pendingAndAppealDays else 0,Overseas.barred d)
def demand982Rows (x : ForeignDocuments) : List Finding :=
  let d := factsOfDemand x
  let r := responseWindow x
  let ok := r.isSome
  let challenge := ok && Overseas.timelyChallenge d
  let yes := instructionIf
  [yes (ok && Overseas.barred d) "On the Secretary's motion exclude the requested foreign documentation in the relevant civil proceeding." ++
     yes (ok && Overseas.complied d) "Substantial timely compliance." ++
     reviewIf (!requestDatesComplete x) "Confirm effective dates, pending periods and any special statutory deadline relief.",
   yes (ok && x.independentCauseEstablished) "Reasonable cause protects affected documents.",
   yes (ok && x.foreignPenalty) "A foreign penalty alone cannot establish cause.",
   yes ok "Formal request.",dateIf ok x.mailed,
   yes x.timeAndPlace "Production time and place.",yes x.insufficiencyReasons "Reasons for insufficiency.",
   yes x.requestedItems "Documentation described.",yes x.statedConsequences "Consequences set out.",
   countIf challenge (d.petitionAfterMail.getD 0) ++ yes challenge "Secretary may seek compliance.",
   yes (challenge && x.petitionDenied) "District court denial is final and appealable.",
   countIf challenge (responseStopped x x.asOf),yes ok "Use the statutory definitions.",
   yes d.overseasRelevant "Overseas and potentially relevant or material.",yes x.booksOrRecords "Books and records included.",
   countIf ok x.extraResponseDays,countIf challenge d.pendingAndAppealDays]
def springProduction (day : Nat) : ForeignDocuments :=
  ⟨true,true,true,true,true,true,true,true,true,⟨2025,1,3⟩,some ⟨2025,1,15⟩,some ⟨2025,1,22⟩,8,
    ⟨2025,4,17⟩,some ⟨2025,4,day⟩,0,true,true,true,false,true,true⟩
theorem pending_days_and_independent_cause :
    responseWindow (springProduction 9) = some (true,true,15,false) ∧
    responseWindow (springProduction 10) = some (true,false,15,true) ∧
    responseWindow {springProduction 10 with independentCauseEstablished := true} = some (true,false,15,false) :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
