import TaxLaw.CheckCaliforniaFundTransfers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck Checkoff California

def firstCheckoff : Fund → Nat
  | .seniors => 1990 | .dementia => 1987 | .endangered => 1983 | .breast => 1992
  | .firefighters => 1993 | .food => 1998 | .officers => 1999 | .cancer => 2008
  | .supplies | .parks => 2012 | .coast => 2013 | .advocacy | .wildlife => 2017
  | .mental => 2021 | .animals | .als => 2024 | .pediatric | .parkinson => 2025

/-- Calendar in which the fund is first subject to the estimate under the cited provision. -/
def estimateStarts : Fund → Option Nat
  | .seniors | .firefighters | .officers | .advocacy => none
  | .dementia => some 2019
  | .endangered | .food => some 2006
  | .coast | .breast => some 2018
  | .supplies => some 2023
  | .wildlife => some 2026
  | f => some (firstCheckoff f + 2)

def cpiFund (previous increaseTenthsPercent : Nat) : Nat :=
  (previous * (1000 + increaseTenthsPercent) + 500) / 1000

def minimumNow (f : Fund) : Option Nat :=
  if (estimateStarts f).any (fun initial => initial ≤ 2025) then
    some (match f with
      | .supplies => cpiFund 257750 33
      | .parks => cpiFund 322550 33
      | .coast => 200000
      | _ => 250000)
  else none

def indexedNext (f : Fund) : Option Nat :=
  if f == .parks || f == .supplies then (minimumNow f).map (cpiFund · 30) else none

theorem published_minima :
    minimumNow .supplies = some 266256 ∧ minimumNow .parks = some 333194 ∧
    indexedNext .supplies = some 274244 ∧ indexedNext .parks = some 343190 ∧
    minimumNow .als = none ∧ minimumNow .animals = none ∧ minimumNow .wildlife = none := by decide +kernel

inductive CheckoffEnd where
  | noFixedSunset
  | repealJanuaryFirst (year : Nat)
  | noTaxYearsFromJanuaryFirstRepealDecemberFirst (year : Nat)
  | inoperativeJanuaryFirstRepealDecemberFirst (year : Nat)
  | expiresAndRepealsDecemberFirst (year : Nat)
  | repealedForTaxYearsBeginningFromJanuaryFirst (year : Nat)
  deriving Repr, DecidableEq, ToJson

/-- The dates in force for TY 2025, excluding later extensions. -/
def scheduledEnd (f : Fund) : CheckoffEnd :=
  match f, ordinaryCutoff f (firstCheckoff f) with
  | .food, _ => .inoperativeJanuaryFirstRepealDecemberFirst 2026
  | .firefighters, some n | .officers, some n => .repealJanuaryFirst n
  | .als, some n => .expiresAndRepealsDecemberFirst n
  | .dementia, some n => .noTaxYearsFromJanuaryFirstRepealDecemberFirst n
  | _, some n => .inoperativeJanuaryFirstRepealDecemberFirst n
  | _, none => .noFixedSunset

def survivesForAllPrior : Fund → Bool
  | .officers | .firefighters | .breast | .cancer | .supplies | .parks | .animals | .food | .pediatric => true
  | _ => false

def annualConditions : Fund → String
  | .seniors => "No statutory minimum."
  | .advocacy => "Overrides §§18873(c), 18874. Section 18730(d) directs inclusion through TY 2030."
  | .firefighters =>
    "Unless extended or deleted by statute before January 1, 2028. After deletion a September 1 forecast below $250,000 makes the article inoperative for tax years beginning from January 1 of that year. The Fire Foundation must post annual distributions by §18803 category for the preceding calendar year."
  | .officers =>
    "Unless deleted by statute before January 1, 2028. From the first calendar year after deletion, by September 1 set and notify the Memorial Commission in writing of next year’s minimum and forecast this year’s receipts. First minimum $250,000. From 2005 apply §17041(h)(2) indexing to the prior minimum by September 1, using CCPI received by August 1 and rounding to dollars. A shortfall repeals for tax years beginning from January 1 that year."
  | .parks | .supplies =>
    "Second calendar year minimum $250,000. From the third year adjust annually by September 1, using all-items CCPI received by August 1 under §17041(h), rounded to the nearest dollar. Also set next year’s minimum."
  | .coast => "The article sets a $200,000 minimum."
  | .als => "From the second calendar year report estimates in writing to Public Health. Section 18882 ends new designations after TY 2030."
  | .food => "The former sunset was subject to deletion or extension by a law enacted before January 1, 2026. SB 881 took effect September 27, 2026. As amended, the article applies to tax years beginning before January 1, 2033 and is repealed December 1, 2033, unless changed by later legislation. The annual minimum still applies."
  | .wildlife => "Following revival under AB 1828, FTB records $0 in 2025 and the $250,000 annual minimum from 2026."
  | _ => "Minimum of $250,000 from the first required forecast."

structure FundEstimate where
  code : Nat
  receivedDollars : Nat
  ftbForecastRemainderDollars : Nat
  deriving Repr, ToJson, FromJson

structure FundContinuation where
  firstAnnualSeptember1ForecastYear : Option Nat
  minimumFor2025 : Option Nat
  september1IndexedMinimumForNextYear : Option Nat
  writtenNoticeDue : Option String
  endsUnder2025Law : CheckoffEnd
  transferAllPreRepealDesignationsUnderFormerTerms : Bool
  otherConditions : String
  deriving Repr, DecidableEq, ToJson

def estimateResult (f : Fund) (shortfall : Bool) : FundContinuation :=
  let ends := if shortfall then
      (if f == .parks then .repealedForTaxYearsBeginningFromJanuaryFirst 2025
        else .noTaxYearsFromJanuaryFirstRepealDecemberFirst 2025)
    else scheduledEnd f
  let notice := if f == .supplies then some "Next minimum to Social Services"
    else if shortfall && f == .dementia then some "Projected shortfall to Public Health" else none
  ⟨estimateStarts f, minimumNow f, indexedNext f, notice, ends, survivesForAllPrior f, annualConditions f⟩

def forecastRun (f : Fund) (x : FundEstimate) : Outcome FundContinuation :=
  let fails := (minimumNow f).any (fun n => x.receivedDollars + x.ftbForecastRemainderDollars < n)
  resolveCases (x.code == f.code) fails (estimateResult f false) (estimateResult f true)

def belowCheckoffMinimum (f : Fund) (n : Nat) : Prop :=
  match f with
  | .coast => n < 200000
  | .supplies => n < 266256
  | .parks => n < 333194
  | .dementia | .endangered | .breast | .food | .cancer | .mental => n < 250000
  | _ => False

def forecastLaw (f : Fund) (x : FundEstimate) : Outcome FundContinuation → Prop :=
  legalCases (f.code = x.code) (belowCheckoffMinimum f (x.ftbForecastRemainderDollars + x.receivedDollars))
    (estimateResult f false) (estimateResult f true)

theorem forecast_agrees (f : Fund) (x : FundEstimate) (y : Outcome FundContinuation) :
    forecastRun f x = y ↔ forecastLaw f x y := by
  unfold forecastRun forecastLaw
  simp only []
  apply cases_agree
  · simp; grind
  · rw [Nat.add_comm x.ftbForecastRemainderDollars]
    cases f <;> simp [minimumNow,estimateStarts,firstCheckoff,cpiFund,belowCheckoffMinimum]

def forecast (f : Fund) : Rule :=
  let sample : FundEstimate := match f with
    | .pediatric | .parkinson => ⟨f.code,0,0⟩
    | _ => ⟨f.code,250000,145000⟩
  rule (forecastLaw f) (forecastRun f) (forecast_agrees f) sample

theorem threshold_reached_or_missed :
    forecastRun .coast ⟨424,199999,1⟩ = .ordinary (estimateResult .coast false) ∧
    forecastRun .coast ⟨424,199999,0⟩ = .special (estimateResult .coast true) ∧
    forecastRun .officers ⟨408,0,0⟩ = .ordinary (estimateResult .officers false) ∧
    scheduledEnd .food = .inoperativeJanuaryFirstRepealDecemberFirst 2026 ∧
    forecastRun .food ⟨407,249999,0⟩ = .special (estimateResult .food true) ∧
    minimumNow .parkinson = none ∧ estimateStarts .parkinson = some 2027 ∧
    minimumNow .pediatric = none ∧ estimateStarts .pediatric = some 2027 ∧
    scheduledEnd .pediatric = .inoperativeJanuaryFirstRepealDecemberFirst 2032 := by decide +kernel

end TaxLaw.CheckCalifornia
