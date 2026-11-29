import TaxLaw.DistrictAction
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
inductive Controversy where
  | exemptStatus | employees | plan | gift | issuer | installments
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Party where
  | organization | serviceRecipient | employer | administrator | qualifiedInterestedEmployee | pbgc
  | donor | prospectiveIssuer | executor | obligated6166 | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure Pleading where
  day : Date
  subject : Controversy
  filedBy : Party
  actualCoveredControversy : Bool
  failureToDetermine : Bool
  fullyElapsedDaysSinceRequest : Nat
  timelyReasonableSteps : Bool
  courtFindsExhaustionOtherwise : Bool
  daysSinceCertifiedOrRegisteredMail : Option Nat
  automaticRevocation6033j : Bool
  initialPlanOrAmendmentOrTermination : Bool
  planAndRequiredAmendmentInEffectBeforeFiling : Bool
  courtSatisfiedOfPlanNotice : Bool
  allOtherObligorsJoined : Bool
  properFilingFactsTimelinesVerifiedNoCalendarOrOtherExceptions : Bool
  deriving Repr, ToJson, FromJson

def eligibleParty (x : Pleading) : Bool :=
  let p := x.filedBy
  match x.subject with
  | .plan => [Party.employer,.administrator,.qualifiedInterestedEmployee,.pbgc].contains p
  | .gift => p == .donor
  | .issuer => p == .prospectiveIssuer
  | .installments => p == .executor || (p == .obligated6166 && x.allOtherObligorsJoined)
  | .employees => p == .serviceRecipient
  | .exemptStatus => p == .organization

def deemedRemedies (x : Pleading) : Bool :=
  x.failureToDetermine && x.timelyReasonableSteps &&
    match x.subject with
    | .exemptStatus => x.fullyElapsedDaysSinceRequest ≥ 270
    | .issuer | .installments => x.fullyElapsedDaysSinceRequest ≥ 180
    | _ => false

def controversyFound (x : Pleading) :=
  x.actualCoveredControversy &&
    match x.subject with
    | .plan => (!x.failureToDetermine || x.initialPlanOrAmendmentOrTermination) &&
         x.planAndRequiredAmendmentInEffectBeforeFiling
    | .gift | .employees => !x.failureToDetermine
    | .exemptStatus => !x.automaticRevocation6033j
    | _ => true

def mailDays (s : Controversy) : Nat := if s == .plan then 91 else 90
theorem last_pleading_day : 91 ≤ mailDays .plan ∧ ¬ 91 ≤ mailDays .gift := by decide
theorem plan_not_deemed (x : Pleading) (h : x.subject = .plan) : deemedRemedies x = false := by
  simp [deemedRemedies,h]
structure CourtScreen where
  partyPermitted : Bool
  covered : Bool
  deemedExhausted : Bool
  exhaustionObstacleHere : Bool
  mailWindowPassed : Bool
  mayBeHeldPrematureForNotice : Bool
  clearOfTheseObstacles : Bool
  deriving Repr, ToJson, DecidableEq
def procedureScreen (x : Pleading) : CourtScreen :=
  let p := eligibleParty x
  let c := controversyFound x
  let d := deemedRemedies x
  let tooEarly := x.failureToDetermine && x.subject == .plan && x.fullyElapsedDaysSinceRequest < 270
  let e := x.subject != .employees && (tooEarly || (!d && !x.courtFindsExhaustionOtherwise))
  let late := x.daysSinceCertifiedOrRegisteredMail.any (fun n => n > mailDays x.subject)
  let premature := x.subject == .plan && !x.courtSatisfiedOfPlanNotice
  ⟨p,c,d,e,late,premature,p && c && !e && !late && !premature⟩
def declaratory (s : Controversy) :=
  direct (fun x : Pleading => x.subject == s) procedureScreen
def pleading7428 : Article "US:7428" := ⟨declaratory .exemptStatus⟩
def pleading7436 : Article "US:7436" := ⟨declaratory .employees⟩
def pleading7476 : Article "US:7476" := ⟨declaratory .plan⟩
def pleading7477 : Article "US:7477" := ⟨declaratory .gift⟩
def pleading7478 : Article "US:7478" := ⟨declaratory .issuer⟩
def pleading7479 : Article "US:7479" := ⟨declaratory .installments⟩
def filing (x : Pleading) : Except String CourtScreen := do
  if !x.day.valid2025 || !x.properFilingFactsTimelinesVerifiedNoCalendarOrOtherExceptions ||
    (x.failureToDetermine && x.daysSinceCertifiedOrRegisteredMail.isSome) then
     throw "Verify 2025 complaint, parties, controversy, mail and court findings including any holiday extensions."
  return procedureScreen x
def judicial (s : Controversy) (p : Party) (n : Nat) (awaiting : Bool := false) : Pleading :=
  ⟨⟨2025,10,23⟩,s,p,true,awaiting,if awaiting then n else 0,true,!awaiting,
    if awaiting then none else some n,false,true,true,true,true,true⟩
end TaxLaw.Proceedings
