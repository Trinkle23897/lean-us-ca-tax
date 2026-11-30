import TaxLaw.ReadingEveryParagraph
import TaxLaw.ReturnDates
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive FilingFinding where
  | instruction (rule : String)
  | deadline (day : Option Date)
  | condition (met : Bool)
  | requiredStatement | inconsistencyPermitted
  | mathError (authority : String)
  | officialDecisionNeeded
  | amountsOnOriginalDay (amounts : List (Date × Nat × Nat × Nat))
  | invalidDates
  deriving Repr,DecidableEq,ToJson

-- A disclosure made to the FTB need not have been made to the IRS.
-- Company-return and K-1 consistency are separate tests.
structure K1Evidence where
  corporateReturnFiled : Bool
  treatmentPossiblyDiffers : Bool
  statementIdentifyingDifference : Bool
  agencySatisfiedConsistentWithOwnerSchedule : Bool
  electedScheduleReliance : Bool
  ownershipAnyTimeInYear : Bool
  itemSoClassifiedByRegulation : Bool
  negligenceOrDisregard : Bool
  deriving Repr,ToJson,FromJson

def appearsDifferent (e : K1Evidence) := !e.corporateReturnFiled || e.treatmentPossiblyDiffers
def scheduleReliance (e : K1Evidence) := e.agencySatisfiedConsistentWithOwnerSchedule && e.electedScheduleReliance
def disclosed (e : K1Evidence) := e.statementIdentifyingDifference || scheduleReliance e
def mayDiffer (e : K1Evidence) := appearsDifferent e && disclosed e
def specialError (e : K1Evidence) :=
  e.ownershipAnyTimeInYear && e.itemSoClassifiedByRegulation &&
    e.corporateReturnFiled && e.treatmentPossiblyDiffers && !disclosed e

theorem absent_return_not_math_error (e : K1Evidence) (unfiled : ¬e.corporateReturnFiled) :
    ¬specialError e ∧ (mayDiffer e ↔ disclosed e) := by
  simp [specialError,mayDiffer,appearsDifferent,unfiled]

theorem owner_schedule_exception (e : K1Evidence) (missing : ¬e.statementIdentifyingDifference)
    (conflict : appearsDifferent e) :
    mayDiffer e ↔ e.agencySatisfiedConsistentWithOwnerSchedule ∧ e.electedScheduleReliance := by
  simp [mayDiffer,disclosed,scheduleReliance,conflict,missing]

structure CorporateYear where
  starts : Date
  ends : Date
  filed : Option Date
  subjectCA11 : Bool
  s1361 : Bool
  cooperative24404 : Bool
  short24634FederalDue : Option Date
  chapter2or3WrongNetIncomeShownForSamePeriod : Bool
  jurisdictionHolidays : List Date
  k1 : K1Evidence
  deriving Repr,FromJson,ToJson

def corporateCalendar (q : CorporateYear) :=
  q.starts.valid && q.ends.valid && q.starts.stamp≤q.ends.stamp &&
    q.filed.all (·.valid) && q.short24634FederalDue.all (·.valid) && q.jurisdictionHolidays.all (·.valid)

def stateCorporateRule (q : CorporateYear) :=
  q.subjectCA11 && q.starts.year ≥ 2016 && corporateCalendar q

-- Flag simultaneous special due-date classifications for separate review
-- only when they give different dates.
def caDeadlineCandidates (q : CorporateYear) :=
  (if q.cooperative24404 then [Returns.fifteenth q.ends 9] else []) ++
  q.short24634FederalDue.toList ++ (if q.s1361 then [Returns.fifteenth q.ends 3] else [])

def caNominalDate (q : CorporateYear) : Option Date :=
  if !stateCorporateRule q then none else
  match caDeadlineCandidates q with
  | [] => some (Returns.fifteenth q.ends 4)
  | first::rest => if rest.all (·==first) then some first else none

def corpDay (q : CorporateYear) (d : Date) := Returns.following d q.jurisdictionHolidays

def sExample (rely : Bool) : CorporateYear :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,some ⟨2026,3,16⟩,true,true,false,none,false,[],
    ⟨true,true,false,true,rely,true,true,false⟩⟩

theorem same_k1_two_elections :
   specialError (sExample false).k1 ∧ ¬specialError (sExample true).k1 ∧
   ((caNominalDate (sExample true)).bind (corpDay (sExample true)))=some ⟨2026,3,16⟩ :=
   by decide +kernel
end TaxLaw.HouseholdCreditsLaw
