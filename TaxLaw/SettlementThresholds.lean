import TaxLaw.FranchiseRightsAdministration
import TaxLaw.SettleDispute
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive SettlementOffice where
  | franchise | boardOfEqualization | department
  deriving Repr, DecidableEq, ToJson, FromJson
def settlementAgency (src : String) :=
  if src == "19442" then SettlementOffice.franchise
  else if src == "32471" then .boardOfEqualization else .department

-- Use official index levels on a common integer scale. The FTB series
-- is DIR's June all-items CCPI with rental-equivalent homeownership.
-- The department series is the Department of Finance's January CCPI.
structure PriceHistory where
  juneDIR : List (Nat × Nat)
  januaryFinance : List (Nat × Nat)
  deriving Repr, ToJson, FromJson
def indexAt (series : List (Nat × Nat)) (year : Nat) : Option Nat := do
  let levels := series.filterMap (fun (y,v) => if y == year then some v else none)
  let v ← levels.head?
  guard (v > 0 && levels.all (· == v))
  return v
def adjustToHundred (dollars prior current : Nat) :=
  max dollars (100 * ((dollars * current + prior * 50) / (100 * prior)))
structure SettlementThreshold where
  dollars : Nat
  referenceYear : Nat
  calculationFrom : Nat
  lastYear : Nat
  priorIndex : Nat
  currentIndex : Nat
  deriving Repr, DecidableEq
def adjustedCeiling (series : List (Nat × Nat)) (accumulate : Bool)
    (s : SettlementThreshold) (year : Nat) : Option SettlementThreshold := do
  let before ← indexAt series s.referenceYear
  let after ← indexAt series year
  let amount := adjustToHundred s.dollars before after
  let next := if accumulate && amount == s.dollars then s.referenceYear else year
  return ⟨amount,next,s.referenceYear,year,before,after⟩
def initialCeiling (dollars first : Nat) : SettlementThreshold := ⟨dollars,first,first,first,1,1⟩
def limitAtSettlement (agency : SettlementOffice) (d : Date) (history : PriceHistory) :
    Option SettlementThreshold := do
  guard d.valid
  match agency with
  | .boardOfEqualization =>
    guard (d.stamp ≥ 20070101)
    return initialCeiling 5000 2007
  | .department =>
    guard (d.stamp ≥ 20240101)
    let fiscalYear := if d.month < 7 then d.year-1 else d.year
    let adjustments := (List.range ((fiscalYear-2024)/5)).map (fun n => 2029 + 5*n)
    adjustments.foldlM (adjustedCeiling history.januaryFinance false) (initialCeiling 11500 2024)
  | .franchise =>
    guard (d.stamp ≥ 20030101)
    -- On January 1 the latest completed annual series ends in the prior
    -- June. In January 2004 it begins and ends in June 2003.
    let years := (List.range (d.year-2004)).map (fun n => 2004+n)
    years.foldlM (adjustedCeiling history.juneDIR true) (initialCeiling 7500 2003)

def settlementIndexRows (agency : SettlementOffice) (d : Date) (h : PriceHistory) :=
  let threshold := limitAtSettlement agency d h
  let state := threshold.getD (initialCeiling 0 0)
  let fixed := [clause threshold.isSome False (Effect.cents (100*state.dollars)),
                 clause threshold.isNone False (.review "Check version dates, source and sequence of index observations."),
                 clause (threshold.isSome && state.currentIndex < state.priorIndex) False
                   (.review "Confirm treatment of a negative price change. Calculated limits use increases only.")]
  match agency with
  | .boardOfEqualization => []
  | .department => [
      directRow true "From July 1, 2029 and each fifth fiscal year, apply the Finance Department's five-year January 1 CCPI increase to the last limit. First comparison begins in 2024. Round to the nearest $100." ++ fixed]
  | .franchise =>
    let adjusts := d.valid && d.year ≥ 2004
    [directRow adjusts "Adjust the $7,500 joint approval threshold each January 1 beginning in 2004.",
     [clause adjusts False (.instruction "DIR annually transmits the June-to-June change in the all-items California CPI adjusted for rental-equivalent homeownership by August 1."),
      clause adjusts False (.deadline ⟨d.year,8,1⟩)],
     directRow adjusts "FTB calculates the annual increase.",
     [clause adjusts False (.instruction "Measure from the later of June 2003 or June preceding the last increase."),
      clause (adjusts && threshold.isSome) False (.deadline ⟨state.calculationFrom,6,1⟩)],
     [clause adjusts False (.instruction "Convert 100% plus the percentage change to a decimal inflation factor."),
      clause (adjusts && threshold.isSome) False (.rate (10000*state.currentIndex) state.priorIndex)],
     directRow adjusts "Multiply the immediately preceding year's adjusted limit by that factor. Round to the nearest $100." ++ fixed]
def examplePrices : PriceHistory :=
  ⟨[(2003,1000),(2004,1004),(2005,1008),(2006,1015)],
    [(2024,1000),(2029,1100),(2034,1210)]⟩
theorem department_adjusts_in_july :
   let dollars := fun date => (limitAtSettlement .department date examplePrices).map (·.dollars)
   dollars ⟨2029,6,30⟩ = some 11500 ∧ dollars ⟨2029,7,1⟩ = some 12700 ∧
   dollars ⟨2034,7,1⟩ = some 14000 ∧
   limitAtSettlement .department ⟨2029,7,1⟩ ⟨[],[(2024,100),(2029,110),(2029,111)]⟩ = none :=
   by decide +kernel
theorem annual_adjustment_carries_subthreshold_growth :
   let dollars := fun year => (limitAtSettlement .franchise ⟨year,1,1⟩ examplePrices).map (·.dollars)
   dollars 2004 = some 7500 ∧ dollars 2005 = some 7500 ∧ dollars 2006 = some 7600 ∧
   dollars 2007 = some 7700 ∧ dollars 2008 = none := by decide +kernel
end TaxLaw.StateProcedureLaw
