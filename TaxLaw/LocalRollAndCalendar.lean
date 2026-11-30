import TaxLaw.AssessorTypes
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure LienTime where
  date : Date
  minuteAfterMidnight : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

def LienTime.valid (t : LienTime) := t.date.valid && t.minuteAfterMidnight < 1440
def LienTime.index (t : LienTime) := t.date.stamp*1440 + t.minuteAfterMidnight
def annualLien (fiscalStart : Nat) : LienTime := ⟨⟨fiscalStart,1,1⟩,1⟩

structure YearCheck where
  fiscalStartYear : Nat
  specificLien : Option LienTime
  specificNextForSameAgency : Option LienTime
  asOf : LienTime
  deriving Repr, ToJson, FromJson

inductive CalendarAnswer where
  | attachment (whenDue : LienTime)
  | inAssessmentYear (inclusiveStart exclusiveEnd : LienTime) (within : Bool)
  deriving Repr, ToJson, DecidableEq

def inYear (start stop d : LienTime) := start.index ≤ d.index && d.index < stop.index

def assessmentWindow (k : String) (x : YearCheck) : Option (Resolution CalendarAnswer) := do
  let regular := annualLien x.fiscalStartYear
  guard (x.fiscalStartYear≥1997)
  let start := x.specificLien.getD regular
  guard start.valid
  if k=="117" || k=="2192" then
    return ⟨true,x.specificLien.isSome,.attachment regular,.attachment regular,.attachment start⟩
  guard (k=="118")
  let next := x.specificNextForSameAgency.getD (annualLien (x.fiscalStartYear+1))
  guard (x.asOf.valid && next.valid && start.index<next.index)
  let yes := CalendarAnswer.inAssessmentYear start next true
  let no := CalendarAnswer.inAssessmentYear start next false
  return .onlyWhen (inYear start next x.asOf) no yes

theorem adjacent_lien_years (a b c x : LienTime) :
    ¬(inYear a b x ∧ inYear b c x) := by simp [inYear]; omega

def midnight (minute : Nat) : YearCheck :=
  ⟨2025,none,none,⟨⟨2026,1,1⟩,minute⟩⟩

theorem year_before_and_at_lien :
    resolve (assessmentWindow "118") (midnight 0)=
      some (.inAssessmentYear (annualLien 2025) (annualLien 2026) true) ∧
    resolve (assessmentWindow "118") (midnight 1)=
      some (.inAssessmentYear (annualLien 2025) (annualLien 2026) false) := by decide +kernel

structure Allocation where
  boardRequiredUnderXIII19 : Bool
  subjectToLocalTax : Bool
  countyDutyToAssess : Bool
  taxesSecuredBySufficientRealLien : Bool
  acquiredAfterLienByPublicEntityAndTransferRequired5081 : Bool
  deriving Repr, ToJson, FromJson

inductive RollIssue where
  | classification (x : Allocation)
  | mechanical (byMechanicalMeans assessorPrepared auditorReproducedWithExtensions : Bool)
  | paperless (auditorAndCollectorConsent supervisorsApprove enteredAllRequiredInformation
                readilyPublicAndUnderstandable : Bool)
  deriving Repr, ToJson, FromJson

inductive Enrollment where
  | outside
  | stateAssessed (applies : Bool)
  | part (secured localPart board : Bool)
  | unsecuredProperty (applies : Bool)
  | mayDisplayInLegiblePublicForm (assessorMayOmitExtensions secondRollCoexists : Bool)
  | mayOmitPhysicalRecords (allRequiredDataAndAccessProvided : Bool)
  deriving Repr, ToJson, DecidableEq

def enrollAssessment : String → RollIssue → Option (Resolution Enrollment)
 | k, .classification x => do
    let state := x.boardRequiredUnderXIII19 && x.subjectToLocalTax
    guard (!(state && x.countyDutyToAssess))
    let publicTransfer := x.acquiredAfterLienByPublicEntityAndTransferRequired5081
    guard (!publicTransfer || x.taxesSecuredBySufficientRealLien)
    match k with
    | "108" => return .onlyWhen state (.stateAssessed false) (.stateAssessed true)
    | "109" => return ⟨true,publicTransfer,.outside,
         .part (state || x.taxesSecuredBySufficientRealLien) x.countyDutyToAssess state,
         .part false x.countyDutyToAssess false⟩
    | "134" => return ⟨true,publicTransfer,.outside,
         .unsecuredProperty (!x.taxesSecuredBySufficientRealLien),.unsecuredProperty true⟩
    | _ => none
 | "109.5", .mechanical machine assessor reproduced =>
    some (.onlyWhen machine .outside (.mayDisplayInLegiblePublicForm assessor (assessor && reproduced)))
 | "109.6", .paperless consent approved recorded publicForm =>
    some (.onlyWhen (consent && approved) .outside (.mayOmitPhysicalRecords (recorded && publicForm)))
 | _,_ => none

def publicParcel (transfer : Bool) : RollIssue :=
  .classification ⟨false,true,true,true,transfer⟩

theorem public_buyer :
    resolve (enrollAssessment "109") (publicParcel false) = some (.part true true false) ∧
    resolve (enrollAssessment "109") (publicParcel true) = some (.part false true false) ∧
    resolve (enrollAssessment "134") (publicParcel true) = some (.unsecuredProperty true) :=
    by decide +kernel

theorem specific_lien_dates (k : String) (x : YearCheck) (v : CalendarAnswer) :
    resolve (assessmentWindow k) x=some v ↔ permits (assessmentWindow k) x v :=
  prescribed_effect (assessmentWindow k) x v

theorem roll_assignment (k : String) (x : RollIssue) (v : Enrollment) :
    resolve (enrollAssessment k) x=some v ↔ permits (enrollAssessment k) x v :=
  prescribed_effect (enrollAssessment k) x v
end TaxLaw.RealEstateLaw
