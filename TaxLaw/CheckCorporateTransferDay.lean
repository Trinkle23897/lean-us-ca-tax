import TaxLaw.CheckCorporateAssetMembership
import TaxLaw.CheckCorporateCaliforniaCharge

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Acquisition
open California (Date)

/-- Both substantially-all and cessation (except winding up) are
    measured as of the proposed earlier date. See 26 CFR 1.381(b)-1. -/
structure TransferTimes where
  completed : Date
  substantiallyAllPassedAndOnlyLiquidationRemains : Option Date
  allRequiredStatementsTimelyAndEffective : Bool
  completionUnreasonablyDelayed : Bool
  acquirerYearEnd : Date
  ifEndsOnWeekendOrHolidayLastOrdinaryBusinessDayBeforeEnd : Option Date
  deriving Repr, ToJson, FromJson

def needsEarlyDay (t : TransferTimes) :=
  t.allRequiredStatementsTimelyAndEffective || t.completionUnreasonablyDelayed

def supportedDates (t : TransferTimes) :=
  t.completed.valid && t.acquirerYearEnd.valid &&
   (!needsEarlyDay t || t.substantiallyAllPassedAndOnlyLiquidationRemains.isSome) &&
   t.substantiallyAllPassedAndOnlyLiquidationRemains.all (fun d => d.valid && d.stamp ≤ t.completed.stamp) &&
   t.ifEndsOnWeekendOrHolidayLastOrdinaryBusinessDayBeforeEnd.all
     (fun d => d.valid && d.stamp < t.acquirerYearEnd.stamp)

def initialDay (t : TransferTimes) :=
  if needsEarlyDay t then t.substantiallyAllPassedAndOnlyLiquidationRemains.getD t.completed else t.completed

def PrimaryDate (t : TransferTimes) (d : Date) :=
  (¬t.allRequiredStatementsTimelyAndEffective ∧ ¬t.completionUnreasonablyDelayed ∧ d = t.completed) ∨
   ((t.allRequiredStatementsTimelyAndEffective ∨ t.completionUnreasonablyDelayed) ∧
     t.substantiallyAllPassedAndOnlyLiquidationRemains = some d)

theorem when_transfer_completes (t : TransferTimes) (ok : supportedDates t) (d : Date) :
    initialDay t = d ↔ PrimaryDate t d := by
  cases h:t.substantiallyAllPassedAndOnlyLiquidationRemains <;>
    simp [supportedDates,needsEarlyDay,h] at ok <;>
    simp [initialDay,PrimaryDate,needsEarlyDay,h] <;> grind

/-- The transfer day itself is a business day even if a weekend or
    holiday. Thus Saturday immediately before a Sunday close can shift. -/
def useYearEnd (t : TransferTimes) (d : Date) :=
  d.stamp < t.acquirerYearEnd.stamp &&
     t.ifEndsOnWeekendOrHolidayLastOrdinaryBusinessDayBeforeEnd.any (·.stamp ≤ d.stamp)

def deemedDay (t : TransferTimes) : Option Date :=
  if supportedDates t then
    some (if useYearEnd t (initialDay t) then t.acquirerYearEnd else initialDay t)
  else none

def ClosingDate (t : TransferTimes) (d : Date) :=
  supportedDates t ∧ ∃ first, PrimaryDate t first ∧
    let lastBusinessDay := ∃ preceding,
      t.ifEndsOnWeekendOrHolidayLastOrdinaryBusinessDayBeforeEnd = some preceding ∧
      preceding.stamp ≤ first.stamp ∧ first.stamp < t.acquirerYearEnd.stamp
    (lastBusinessDay ∧ d = t.acquirerYearEnd) ∨ (¬lastBusinessDay ∧ d = first)

theorem closing_on_holiday (t : TransferTimes) (d : Date) :
    deemedDay t = some d ↔ ClosingDate t d := by
  by_cases ok:supportedDates t
  · cases h:t.ifEndsOnWeekendOrHolidayLastOrdinaryBusinessDayBeforeEnd <;>
      simp [deemedDay,ClosingDate,ok,←when_transfer_completes t ok,useYearEnd,h] <;> grind
  · simp [deemedDay,ClosingDate,ok]

def saturday : TransferTimes :=
  ⟨⟨2025,12,19⟩,some ⟨2025,11,29⟩,false,true,⟨2025,11,30⟩,some ⟨2025,11,28⟩⟩

theorem before_weekend_close :
    deemedDay saturday = some ⟨2025,11,30⟩ ∧
    deemedDay {saturday with completionUnreasonablyDelayed := false} = some ⟨2025,12,19⟩ :=
   by decide +kernel

end Acquisition
end TaxLaw.CheckCorporate
