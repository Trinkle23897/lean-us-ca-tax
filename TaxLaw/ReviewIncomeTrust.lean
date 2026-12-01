import TaxLaw.ReviewEvidence
import TaxLaw.PreviousTrustReturns
import TaxLaw.Options

namespace TaxLaw.TrustEvidence
open Lean CodeConstructionLaw ReviewEvidence
open California (Date)
open IncomeDeductionsLaw (PriorAccumulation)

/-- Annual ordinary underpayment percentages, in calendar-quarter order.
    IRB 2025-48, historical §6621 tables. -/
def rates : Nat → List Nat
  | 1996 => [9,8,9,9]
  | 1997 => [9,9,9,9]
  | 1998 => [9,8,8,8]
  | 1999 => [7,8,8,8]
  | 2000 => [8,9,9,9]
  | 2001 => [9,8,7,7]
  | 2002 => [6,6,6,6]
  | 2003 => [5,5,5,4]
  | 2004 => [4,5,4,5]
  | 2005 => [5,6,6,7]
  | 2006 => [7,7,8,8]
  | 2007 => [8,8,8,8]
  | 2008 => [7,6,5,6]
  | 2009 => [5,4,4,4]
  | 2010 => [4,4,4,4]
  | 2011 => [3,4,4,3]
  | 2012 => [3,3,3,3]
  | 2013 => [3,3,3,3]
  | 2014 => [3,3,3,3]
  | 2015 => [3,3,3,3]
  | 2016 => [3,4,4,4]
  | 2017 => [4,4,4,4]
  | 2018 => [4,5,5,5]
  | 2019 => [6,6,5,5]
  | 2020 => [5,5,3,3]
  | 2021 => [3,3,3,3]
  | 2022 => [3,4,5,6]
  | 2023 => [7,7,7,8]
  | 2024 => [8,8,8,8]
  | 2025 => [7,7,7,7]
  | _ => []

/-- Intersect (start,finish] with each quarterly rate period. -/
def quarter (start finish : Date) (year q rate : Nat) : Reciprocal.Span :=
  let first := Date.mk year (q*3+1) 1
  let next := ISO.afterMonths first 3
  let days := min (civilDay finish+1) (civilDay next) -
    max (civilDay start+1) (civilDay first)
  ⟨days,100*rate,(Date.mk year 2 29).valid⟩

def periods (start finish : Date) : List Reciprocal.Span :=
  let lo := max start.year 1996
  let hi := min finish.year 2025
  (List.range (hi+1-lo)).flatMap fun j =>
    let year := lo+j
    ((rates year).zipIdx.map fun (r,i) => quarter start finish year i r).filter (·.days > 0)

/-- Adjacent intervals at the same rate and day-count basis can be
    reported as a single interval. Compare schedules without expanding days. -/
def schedule (spans : List Reciprocal.Span) : List ((Nat × Bool) × Nat) :=
  spans.foldr (fun s more =>
    let rate := (s.annualBP,s.leap)
    if s.days == 0 then more
    else match more with
      | (r,n) :: tail => if r == rate then (r,n+s.days) :: tail else (rate,s.days) :: more
      | [] => [(rate,s.days)]) []

structure SingleDistribution where
  ledger : PriorAccumulation
  oneDistributionActualDateMethod : Bool
  date : Date
  completePriorRecomputationsAndEligibleUNIPool : Bool
  deriving Repr, ToJson, FromJson

def initial (day : Date) (halves : Nat) : Date :=
  let m := 12*day.year + day.month-1-6*halves
  let month := m%12+1
  let d := if month == 6 && day.day == 31 then 30 else day.day
  ⟨m/12,month,d⟩

/-- Use the actual date election in the Form 3520 instructions. Require a
    valid anniversary and a complete post-1995 period. The earlier simple
    interest component is computable here for a December 31 distribution. -/
def interest (x : SingleDistribution) : Option (Nat × Bool) := do
  let a := x.ledger
  if !a.now.foreignNow then return (0,true)
  guard (x.completePriorRecomputationsAndEligibleUNIPool && x.date.valid)
  let tax ← a.partialTax
  if tax == 0 then return (0,true)
  guard (x.oneDistributionActualDateMethod && x.date.year ≥ 1996 && x.date.year ≤ 2025 &&
    a.weight.2 > 0 && PriorAccumulation.descending a.interestPool)
  let begin := initial x.date a.halves
  let cutoff := Date.mk 1995 12 31
  guard (begin.valid && begin.stamp ≤ x.date.stamp)
  let past := min 38 (a.halves - 2*(x.date.year-1995))
  guard (begin.stamp ≥ cutoff.stamp || (x.date.month == 12 && x.date.day == 31))
  let first := if begin.stamp < cutoff.stamp then cutoff else begin
  let segments := periods first x.date
  guard ((segments.map (·.days)).sum == civilDay x.date - civilDay first)
  let agrees := (a.verifiedPeriodThrough1995InHalfYearsSince1977 == 0 ||
    a.verifiedPeriodThrough1995InHalfYearsSince1977 == past) &&
    a.completeDailyPeriodsSince1995.all (fun previous => schedule previous == schedule segments)
  let resolved := {a with
    verifiedPeriodThrough1995InHalfYearsSince1977 := past,
    completeDailyPeriodsSince1995 := some segments}
  let cents ← resolved.interest
  return (cents,agrees)

def trust (x : SingleDistribution) : List (Norm Effect) :=
  let applicable := x.ledger.now.foreignNow
  let result := interest x
  let (amount,agrees) := result.getD (0,true)
  [clause applicable False (.units "weighted period in half years" x.ledger.halves),
   clause (applicable && result.isNone) False
     (.missing "Complete §667 recomputations, adjusted UNI, actual-date election and supported rate period."),
   clause (applicable && result.isSome) (!agrees) (.cents amount),
   clause applicable False (.barred "Deduction of the §668 interest charge."),
   clause (applicable && !agrees) False
     (.conflict "Prior periods disagree with the dates and published rates.")]

def yearEnd : SingleDistribution :=
  ⟨IncomeDeductionsLaw.priorDistributions,true,⟨2025,12,31⟩,true⟩

set_option maxRecDepth 65536 in
theorem dated_interest :
    yearEnd.ledger.partialTax = some 647 ∧
    ((periods (initial yearEnd.date yearEnd.ledger.halves) yearEnd.date).map (·.days)).sum = 731 ∧
    interest yearEnd = some (10470,true) ∧
    interest {yearEnd with completePriorRecomputationsAndEligibleUNIPool := false} = none :=
  by decide +kernel

theorem year_and_quarter_intervals :
    let calculated := schedule (periods ⟨2023,12,31⟩ yearEnd.date)
    calculated = schedule [⟨366,800,true⟩,⟨365,700,false⟩] ∧
    calculated ≠ schedule [⟨365,800,true⟩,⟨365,700,false⟩] := by decide +kernel

end TaxLaw.TrustEvidence
