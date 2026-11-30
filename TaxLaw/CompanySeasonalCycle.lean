import TaxLaw.CompanyAnnualizedPeriods

namespace TaxLaw.CorporateEarningsLaw
open Lean
open Payments (Four)

-- Keep each year's own denominator. A percentage of the sum of
-- the three years can give a different eligibility conclusion.
structure ThreeSeasons where
  year2022 : List Int
  year2023 : List Int
  year2024 : List Int
  deriving Repr, ToJson, FromJson
def completeSeasons (h : ThreeSeasons) :=
  [h.year2022,h.year2023,h.year2024].all (fun y => y.length == 12 && y.sum > 0)
def sameMonths (x : List Int) (skip width : Nat) : Advance.HistoryMonths :=
  ⟨x.sum.toNat,((x.drop skip).take width).sum⟩
def basePeriod (h : ThreeSeasons) (skip width : Nat) :=
  Advance.average (sameMonths h.year2022 skip width) (sameMonths h.year2023 skip width)
    (sameMonths h.year2024 skip width)
def strongestSeason (h : ThreeSeasons) : Option Rat := do
  guard (completeSeasons h)
  let windows ← (List.range 7).mapM (fun i => basePeriod h i 6)
  return windows.foldl max 0
structure SeasonalMethod where
  history : ThreeSeasons
  currentMonths : List Int
  periods : List WorksheetTax
  ordinaryHistoryRulesEstablished : Bool
  deriving Repr, FromJson, ToJson
structure SeasonalTax where
  filingMonth : Nat
  highestSix : Int × Nat
  monthsBefore : Int × Nat
  throughMonth : Int × Nat
  currentIncomeBefore : Int
  annualizedTaxable : Int × Nat
  annualRegular : Nat
  cumulativeTargetCents : Nat
  deriving Repr, ToJson, DecidableEq

def seasonalProjection (t : EstimateRegime) (s : SeasonalMethod) (k : Fin 4) :
    Option (Option SeasonalTax) := do
  guard s.ordinaryHistoryRulesEstablished
  let highest ← strongestSeason s.history
  if 10*highest < 7 then return none
  guard (s.periods.length == 4 && s.currentMonths.length == 12)
  let tax ← s.periods[k.val]?
  guard (worksheetReady t tax)
  let month := (statutoryDay t.ca t.kind k).month
  let prior ← basePeriod s.history 0 (month-1)
  let through ← basePeriod s.history 0 month
  guard (prior > 0 && through ≥ 0)
  let period := (s.currentMonths.take (month-1)).sum
  let taxable := (period:Rat)/prior + tax.afterScalingIncome
  let regular := annualRegularDollars t tax taxable
  let scaled ← Advance.seasonal (fun n => (annualRegularDollars t tax (n+tax.afterScalingIncome):Rat))
      ⟨highest,prior,through,period⟩
  let cumulative := max (100*t.minimum) (sufficientCents (scaled+tax.otherTaxes-tax.credits))
  return some ⟨month,exactFraction highest,exactFraction prior,exactFraction through,period,
    exactFraction taxable,regular,cumulative⟩

structure ProjectionMethods where
  annual : Option AnnualIncomeMethod := none
  seasonal : Option SeasonalMethod := none
  deriving FromJson, ToJson, Repr
structure PeriodProjection where
  annual : Option AnnualIncomeTax
  seasonal : Option SeasonalTax
  deriving ToJson, DecidableEq, Repr
def assessProjection (t : EstimateRegime) (s : ProjectionMethods) (k : Fin 4) : Option PeriodProjection := do
  let a ← match s.annual with
    | none => pure none
    | some x => (annualProjection t x k).map some
  let z ← match s.seasonal with
    | none => pure none
    | some x => seasonalProjection t x k
  return ⟨a,z⟩
def companyProjections (t : EstimateRegime) (s : ProjectionMethods) :=
  quarterNumbers.mapM (assessProjection t s)
def atPeriod (q : List PeriodProjection) (k : Fin 4) := q[k.val]?.getD ⟨none,none⟩

def requiredAlternatives (normal : Four) (periods : List PeriodProjection) : Four :=
  let installment := fun (i : Fin 4) paid =>
    let p := atPeriod periods i
    Advance.alternative normal i paid (p.annual.map (·.netAnnualTax)) (p.seasonal.map (·.cumulativeTargetCents))
  let a := installment 0 0
  let b := installment 1 a
  let c := installment 2 (a+b)
  ⟨a,b,c,installment 3 (a+b+c)⟩
def annualOnly (ca : Bool) (month : Nat) : ProjectionMethods :=
  {annual := some (realizedDuring ca month)}
def federalRecognition (month : Nat) :=
  (companyProjections (normalEstimate false) (annualOnly false month)).map
    (requiredAlternatives (Advance.ordinary false 19144 0))

def monthsSeason (shift : Nat) : List Int :=
  [5000,5000,5000,5000,5000,5000+shift,11000-shift,11000,11000,11000,11000,15000]
def halfYearTrade (shift : Nat) : SeasonalMethod :=
  let year := monthsSeason shift
  ⟨⟨year,year,year⟩,monthsSeason 0,List.replicate 4 ordinaryProjection,true⟩
set_option maxRecDepth 100000 in
theorem at_seventy_percent :
    ((seasonalProjection (normalEstimate true) (halfYearTrade 0) 0).join.map (·.cumulativeTargetCents)) = some 176800 ∧
    seasonalProjection (normalEstimate true) (halfYearTrade 1) 0 = some none := by decide +kernel
set_option maxRecDepth 100000 in
theorem later_quarter_catches_up :
    federalRecognition 3 = some ⟨478600,478600,478600,478600⟩ ∧
    federalRecognition 4 = some ⟨0,0,1435800,478600⟩ ∧
    federalRecognition 7 = some ⟨0,0,0,1914400⟩ ∧
    federalRecognition 10 = some zeroPayments := by decide +kernel
end TaxLaw.CorporateEarningsLaw
