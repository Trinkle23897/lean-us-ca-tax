import TaxLaw.ReviewEvidence
import TaxLaw.AccrualAcrossTaxPeriods

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (periodShortBP taxInterestIssue)

/-- Unrounded rate in ten-thousandths of one percentage point, on the
    daily-compounding basis. Euclidean division also resolves signed ties upward. -/
def nearestPercent (rate : Int) := (rate + 5000) / 10000

theorem half_rounds_up (n : Int) :
    nearestPercent (10000*n+4999) = n ∧ nearestPercent (10000*n+5000) = n+1 := by
  unfold nearestPercent
  omega

structure ShortRateUse where
  accrualDay : Date
  individual6654YearEnd : Option Date
  /-- Optional monthly observation for the selected determination month. -/
  dailyRateTenThousandthsPercent : Option Int
  deriving Repr, ToJson, FromJson

def shortRatePeriod (x : ShortRateUse) : Option Date := do
  guard (x.accrualDay.valid && x.individual6654YearEnd.all Date.valid)
  if let some periodEnd := x.individual6654YearEnd then
    let fourth := Procedure.months periodEnd 4
    if x.accrualDay.year == fourth.year && x.accrualDay.month == fourth.month && x.accrualDay.day ≤ 15 then
      return Procedure.months periodEnd 3
  return x.accrualDay

def shortDeterminationMonth (day : Date) : Date :=
  Remedy.back ⟨day.year,3*day.quarter-2,1⟩ 3

def publishedShortPercent (x : ShortRateUse) : Option Int := do
  let d ← shortRatePeriod x
  guard (Remedy.shortYears d)
  return ((periodShortBP (civilDay d) / 100 : Nat) : Int)

def roundedFederalRate (x : ShortRateUse) : Option Int := do
  let _ ← shortRatePeriod x
  (publishedShortPercent x).orElse fun _ => x.dailyRateTenThousandthsPercent.map nearestPercent

def rateTerms (x : ShortRateUse) : List (Norm Effect) :=
  let firstMonth := (shortRatePeriod x).map shortDeterminationMonth
  let rate := roundedFederalRate x
  let published := publishedShortPercent x
  let observed := x.dailyRateTenThousandthsPercent.map nearestPercent
  let short := 100*rate.getD 0
  [clause firstMonth.isSome False (.date (firstMonth.getD x.accrualDay)),
   clause (published.isSome && observed.isSome) False (.finding "Observation rounds to the IRS published rate" (observed == published)),
   clause rate.isNone False (.missing "Valid accrual date and daily-compounding short-term observation or quarterly IRS rate."),
   clause rate.isSome False (.units "rounded federal short-term rate in basis points" short),
   clause rate.isSome False (.units "ordinary rate in basis points" (short+300)),
   clause (rate.isSome && x.individual6654YearEnd.isNone) False
     (.units "corporate overpayment through 10,000 dollars in basis points" (short+200)),
   clause (rate.isSome && x.individual6654YearEnd.isNone) False
     (.units "corporate overpayment excess in basis points" (short+50)),
   clause (rate.isSome && x.individual6654YearEnd.isNone) False
     (.units "qualifying large corporate underpayment after applicable date in basis points" (short+500))]

def aprilRate : ShortRateUse := ⟨taxInterestIssue.settled,none,none⟩
def statutoryRate : Rule := rule rateTerms aprilRate

theorem april_estimate_and_quarter :
    let est := {aprilRate with individual6654YearEnd := some ⟨2025,12,31⟩}
    (shortRatePeriod aprilRate).map shortDeterminationMonth = some ⟨2026,1,1⟩ ∧
    roundedFederalRate aprilRate = some 3 ∧
    roundedFederalRate {est with accrualDay := ⟨2026,4,15⟩} = some 4 ∧
    roundedFederalRate est = some 3 ∧
    roundedFederalRate {aprilRate with dailyRateTenThousandthsPercent := some 35000} = some 3 ∧
    roundedFederalRate {aprilRate with accrualDay := ⟨2026,2,29⟩} = none := by decide +kernel
end TaxLaw.ReviewCorporate
