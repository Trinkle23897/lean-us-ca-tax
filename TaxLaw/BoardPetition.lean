import TaxLaw.PhysicalMaterials
import TaxLaw.BusinessDays
namespace TaxLaw.BoardRoll
open SourceReading Procedure Merchants Lean
inductive Contest where
 | unit | other | allocation | escaped (noticeDeadline : Date)
 deriving DecidableEq,Repr,ToJson,FromJson
def lastDay : Contest → Date
 | .unit | .allocation => ⟨2025,7,20⟩
 | .other => ⟨2025,9,20⟩
 | .escaped d => d
theorem published_calendar :
 Returns.following (lastDay .unit) [] = some ⟨2025,7,21⟩ ∧
 Returns.following (lastDay .other) [] = some ⟨2025,9,22⟩ := by decide +kernel
def noticeValid (k : Contest) (onDay : Date) (holidays : List Date) :=
 let cutoff : Date := match k with
  | .unit => ⟨2025,6,1⟩ | .other => ⟨2025,7,31⟩
  | .allocation => ⟨2025,6,15⟩ | .escaped d => d
 onDay.valid2025 && (Returns.following cutoff holidays).any (fun d => onDay.stamp ≤ d.stamp) &&
 (match k with | .escaped d => civilDay onDay + 50 ≤ civilDay d | _ => true)
structure Petition where
 kind : Contest
 noticeMailed : Date
 closedDays : List Date
 extensionApprovedThrough : Option Date
 firstWrittenTimelyExtension : Bool
 delivered : Date
 inWritingSignedSpecificAtHeadquarters : Bool
 attacksTotal : Bool
 assessedDollars : Nat
 correctedAfterHearingDollars : Option Nat
 correctionToSucceedingRoll : Bool
 deriving Repr,ToJson,FromJson
def procedureMet (q : Petition) :=
 q.inWritingSignedSpecificAtHeadquarters && !(q.kind == .allocation && q.attacksTotal)
def differenceCents (nextRoll : Bool) (was corrected : Nat) : Int :=
 ((corrected:Int)-was)*(if nextRoll then 109 else 100)
theorem successor_carries_delta (w c : Nat) :
 differenceCents true w c = differenceCents false w c + 9*((c:Int)-w) := by
 unfold differenceCents; simp; omega
structure Finding where
 filingDeadline : Date
 receivedOnTime : Bool
 entitledToHearing : Bool
 yearEndDecisionDateApplies : Bool
 adjustedAssessmentDeltaCents : Option Int
 deriving Repr,ToJson,DecidableEq
def process (q : Petition) : Except String Finding := do
 let base := lastDay q.kind
 if !noticeValid q.kind q.noticeMailed q.closedDays || !q.delivered.valid ||
  q.delivered.stamp<q.noticeMailed.stamp || !q.closedDays.all (·.valid) then
  throw "核对通知及交付日期、假日。特殊送达或通知有瑕疵时需要审核。"
 let some initial := Returns.following base q.closedDays | throw "核对法定末日"
 if let some e := q.extensionApprovedThrough then
   if q.kind == .allocation || !q.firstWrittenTimelyExtension || !e.valid ||
    e.stamp < initial.stamp || civilDay e > civilDay initial + 15 then
    throw "不能确定本条适用的延期"
 let some due := Returns.following (q.extensionApprovedThrough.getD base) q.closedDays
   | throw "核对延期后末日"
 let timely := decide (q.delivered.stamp ≤ due.stamp)
 let heard := timely && procedureMet q
 let amendment := if heard && q.kind != .allocation then
   q.correctedAfterHearingDollars.map (differenceCents q.correctionToSucceedingRoll q.assessedDollars)
  else none
 let annual := match q.kind with | .escaped _ => false | _ => true
 return ⟨due,timely,heard,annual,amendment⟩
def summer (k : Contest) (last : Nat) : Petition :=
 ⟨k,⟨2025,5,28⟩,[],none,false,⟨2025,if k==.other then 9 else 7,last⟩,
  true,true,1000000,some 800000,true⟩
def extensionAllowed (used timelyWritten : Bool) (daysAdded : Nat) :=
 !used && timelyWritten && daysAdded≤15
def hearingNotice (california boardAddress : Bool) (workingDays : Nat) :=
 california && boardAddress && workingDays≥10
def businessDay : Article "CA:724" :=
  ⟨onFacts (fun q : Date × List Date =>
    let (day,holidays) := q
    Returns.following day holidays)⟩
def phone : Article "CA:725" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (periodDays,sameDayCalled,_lateOrUnreceived) := q
    (periodDays≥10 || sameDayCalled,false))⟩
def unitaryMail : Article "CA:731" :=
  ⟨direct (fun q : Petition => q.kind == .unit) process⟩
def otherMail : Article "CA:732" :=
  ⟨direct (fun q : Petition => q.kind == .other) process⟩
def lastChance : Article "CA:733" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool × Bool =>
    let (used,timelyWritten,days,finalDeadlineOver,timelyPetition) := q
    (extensionAllowed used timelyWritten days,finalDeadlineOver && !timelyPetition))⟩
def requiredPetition : Article "CA:741" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (written,specific,deliveredToBoardSacramento) := q
    written && specific && deliveredToBoardSacramento)⟩
def lead : Article "CA:742" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (ca,mailedOnRecord,leadDays) := q
    hearingNotice ca mailedOnRecord leadDays)⟩
def deliberations : Article "CA:743" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (continued,goodCause,privatePhase,deliberationAfterEvidence,recordRequested,fullRecord) := q
    (!continued || goodCause) && (!privatePhase || deliberationAfterEvidence) && (!recordRequested || fullRecord))⟩
def adjustment : Article "CA:744" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (next,was,corrected) := q
    differenceCents next was corrected)⟩
def allocatedNotice : Article "CA:746" :=
  ⟨direct (fun q : Petition => q.kind == .allocation) process⟩
def noTotal : Article "CA:747" :=
  ⟨direct (fun q : Petition => q.kind == .allocation) procedureMet⟩
def allocationHearing : Article "CA:748" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (ca,mailedOnRecord,leadDays) := q
    hearingNotice ca mailedOnRecord leadDays)⟩
def decision : Article "CA:749" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (timelyFindingsRequest,included,mailed,byDecember31,applies743) := q
    applies743 && mailed && byDecember31 && (!timelyFindingsRequest || included))⟩
def correctAfterRoll : Article "CA:758" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (priorNoticeDays,filingDays) := q
    priorNoticeDays≥30 && filingDays≥50)⟩
def finalEscape : Article "CA:759" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool × Bool =>
    let (used,timelyWritten,days,deadlineOver,timelyPetition) := q
    (extensionAllowed used timelyWritten days,deadlineOver && !timelyPetition))⟩
end TaxLaw.BoardRoll
