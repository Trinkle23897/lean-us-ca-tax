import TaxLaw.CompanyBusinessTests
import TaxLaw.PlanEnroll

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan California

inductive ParentalCause where
  | pregnancy | birth | adoptivePlacement | immediateCare | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure ParentalHours where
  cause : ParentalCause
  beginsIn : Nat
  daysOff : Nat
  hoursNormallyCredited : Option Nat
  actualBeginningYearHours : Nat
  evidenceRequired : Bool
  causeAndDaysProvedOnTime : Bool
  deriving Repr, ToJson, FromJson

def parentalHoursAllowed (p : ParentalHours) :=
  if p.cause == .other || (p.evidenceRequired && !p.causeAndDaysProvedOnTime) then 0
  else min 501 (p.hoursNormallyCredited.getD (8*p.daysOff))

def parentalCreditYear (p : ParentalHours) :=
  if p.actualBeginningYearHours ≤ 500 && p.actualBeginningYearHours+parentalHoursAllowed p > 500
  then p.beginsIn else p.beginsIn+1

structure PlanServiceWindow where
  retainedPrebreakYears : Nat
  priorConsecutiveBreaks : Nat
  yearsAfterBreakExcludingCurrent : Nat
  vestInEmployerPortionBeforeBreak : Bool
  eligibilityAndVestingPeriodYear : Nat
  parental : ParentalHours
  employmentHours : Nat
  maritimeDays : Nat
  seasonalEquivalenceMet : Bool
  deriving Repr, ToJson, FromJson

def fullServiceYear (x : PlanServiceWindow) :=
  x.employmentHours ≥ 1000 || x.maritimeDays ≥ 125 || x.seasonalEquivalenceMet

def hoursForBreak (x : PlanServiceWindow) :=
  x.employmentHours + if x.eligibilityAndVestingPeriodYear == parentalCreditYear x.parental
    then parentalHoursAllowed x.parental else 0

def newBreak (x : PlanServiceWindow) := !fullServiceYear x && hoursForBreak x ≤ 500
def yearsAfter (x : PlanServiceWindow) := x.yearsAfterBreakExcludingCurrent+if fullServiceYear x then 1 else 0

def belowParityRule (x : PlanServiceWindow) :=
  !x.vestInEmployerPortionBeforeBreak && max 5 x.retainedPrebreakYears ≤ x.priorConsecutiveBreaks

def mandatoryYearsAfterReentry (twoYearRule : Bool) (x : PlanServiceWindow) :=
  let hold := x.priorConsecutiveBreaks > 0 && (belowParityRule x || yearsAfter x == 0 ||
    (twoYearRule && x.retainedPrebreakYears < 2))
  yearsAfter x + if hold then 0 else x.retainedPrebreakYears

def serviceCreditAndAbsence (x : PlanServiceWindow) : List Finding :=
  let p := x.parental
  let credit := parentalHoursAllowed p
  let pay := credit > 0
  let y := parentalCreditYear p
  let count := countIf pay
  let reason := fun (r : ParentalCause) => countIf (pay && p.cause == r) credit
  [instructionIf (belowParityRule x) "May drop pre-break service when consecutive breaks reach parity.",
   countIf true 5,
   countIf true x.retainedPrebreakYears,
   instructionIf (belowParityRule x) "Drop disregarded years from later parity tests.",
   instructionIf (!x.vestInEmployerPortionBeforeBreak) "No nonforfeitable employer-funded benefit.",
   instructionIf pay "Eligible parental absence.",
   reason .pregnancy,
   reason .birth,
   reason .adoptivePlacement,
   reason .immediateCare,
   countIf true (hoursForBreak x) ++ instructionIf pay "These extra hours prevent breaks only.",
   count credit,
   countIf (pay && p.hoursNormallyCredited.isSome) (p.hoursNormallyCredited.getD 0),
   countIf (pay && p.hoursNormallyCredited.isNone) (8*p.daysOff),
   countIf pay 501,
   count y,
   countIf (pay && y == p.beginsIn) y,
   countIf (pay && y > p.beginsIn) y,
   instructionIf pay "Use applicable service measurement year.",
   instructionIf (p.evidenceRequired && !p.causeAndDaysProvedOnTime) "Withhold credit until timely required evidence.",
   instructionIf p.evidenceRequired "Verify statutory cause.",
   countIf p.evidenceRequired p.daysOff]

def protectedParent (hours : Nat) : PlanServiceWindow :=
  ⟨2,1,0,true,2025,⟨.birth,2025,12,none,hours,true,true⟩,hours,0,false⟩

theorem absence_cannot_create_ordinary_year :
    !newBreak (protectedParent 405) ∧ !fullServiceYear (protectedParent 405) ∧
    newBreak (protectedParent 404) ∧
    parentalCreditYear (protectedParent 404).parental = 2026 ∧
    parentalCreditYear (protectedParent 501).parental = 2026 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
