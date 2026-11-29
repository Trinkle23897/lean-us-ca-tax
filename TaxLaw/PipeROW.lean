import TaxLaw.ForestParcels
namespace TaxLaw.CountyMarket
open SourceReading Procedure Merchants Lean
-- One taxpayer's intercounty right of way in one density category.
-- For a board-confirmed abandonment report the ceiling, not a point
-- estimate. The schedule presumes value, not immunity to rebuttal.
inductive Abandon where | none | oneRecognizedIncrement | all
 deriving DecidableEq,Repr,ToJson,FromJson
structure Segment where
 fiscalStart : Nat
 eligibleAndNoPriorSettlement : Bool
 statutoryClass : Nat
 hundredthsOfMile : Nat
 inflationNumerator : Nat
 inflationDenominator : Nat
 enrolledPipelines : Nat
 removalFinding : Abandon
 assessmentUsesMethod : Bool
 valueRebutted : Bool
 pendingRightToAssessSuit : Bool
 deriving Repr,ToJson,FromJson
def base (cat : Nat) := if cat == 1 then 20000 else if cat == 2 then 12000 else 9000
def inPeriod (start : Nat) := start ≥ 1984 && start ≤ 2025
def eighths (pipes : Nat) (abandoned : Abandon) :=
 let full := 8 + 4 * min 2 (pipes-1)
 match abandoned with
 | .all => 2
 | .oneRecognizedIncrement => full-3
 | .none => full
theorem two_pipeline_ceiling (n : Nat) (a : Abandon) : eighths n a ≤ 16 := by
 cases a <;> simp only [eighths] <;> omega
theorem all_abandoned_ceiling (n : Nat) : eighths n .all = 2 := rfl
structure Method where
 baseYearCents : Nat
 scheduleCents : Nat
 maximumOnly : Bool
 rightToAssessContestable : Bool
 dismissPendingRightChallenge : Bool
 valuationPresumed : Bool
 deriving Repr,DecidableEq,ToJson
def calculation (x : Segment) : Method :=
 let first := base x.statutoryClass * x.hundredthsOfMile
 let d := x.inflationDenominator*8
 let n := first*x.inflationNumerator*eighths x.enrolledPipelines x.removalFinding
 let maximumOnly := x.removalFinding != .none
 ⟨first, (if maximumOnly then n/d else (2*n+d)/(2*d)), maximumOnly,
  !x.assessmentUsesMethod, x.assessmentUsesMethod && x.pendingRightToAssessSuit,
   x.assessmentUsesMethod && !x.valueRebutted⟩
def evalSegment (x : Segment) : Except String Method :=
 if inPeriod x.fiscalStart && x.eligibleAndNoPriorSettlement && x.hundredthsOfMile>0 &&
 x.statutoryClass>0 && x.statutoryClass≤5 && x.inflationDenominator>0 && x.inflationNumerator>0 &&
 (if x.removalFinding == .oneRecognizedIncrement then x.enrolledPipelines≥2 else x.enrolledPipelines≥1)
 then .ok (calculation x) else .error "需核对地役权、历史和解、计税年、管线及类别"
theorem method_is_rebuttable (x : Segment) (h : x.assessmentUsesMethod)
 (v : x.valueRebutted) : (calculation x).valuationPresumed = false ∧
 (calculation x).rightToAssessContestable = false := by simp [calculation,h,v]
def runOfPipes (event : Abandon) : Segment :=
 ⟨2025,true,2,2500,232,100,3,event,true,false,true⟩
def wholeCounty (enrolledAndBases : List (Nat × Nat)) :=
 ((enrolledAndBases.map Prod.fst).sum,enrolledAndBases.map Prod.snd)
def intercounty : Article "CA:401.8" :=
  ⟨onFacts (fun q : Nat × List (Nat × Nat) =>
    let (fy,segments) := q
    if fy ≥ 1995 then some (wholeCounty segments) else none)⟩
def rights : Article "CA:401.10" :=
  ⟨onFacts evalSegment⟩
def preserveSettlement : Article "CA:401.12" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (separate,prior,countyAndTaxpayer) := q
    separate && prior && countyAndTaxpayer)⟩
def whollyLocal : Article "CA:401.13" :=
  ⟨onFacts (fun q : Nat × List (Nat × Nat) =>
    let (year,pieces) := q
    if year ≥ 1998 then some (wholeCounty pieces) else none)⟩
end TaxLaw.CountyMarket
