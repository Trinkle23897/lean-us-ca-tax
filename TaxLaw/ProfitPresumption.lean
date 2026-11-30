import TaxLaw.DeductibleExpenses
import TaxLaw.Options

namespace TaxLaw.IncomeDeductionsLaw
open Lean
open CodeConstructionLaw (Plan clause readPlan Judgments)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure ActivityYear where
  grossReceiptsLessCostOfGoodsSold : Nat
  deductionsIrrespectiveOfProfit : Nat
  deductionsIfForProfit : Nat
  deriving Repr, ToJson, FromJson

def hasProfit (year : ActivityYear) :=
  decide (year.deductionsIrrespectiveOfProfit + year.deductionsIfForProfit <
    year.grossReceiptsLessCostOfGoodsSold)

/-- §183(b)(2), before the other itemized deduction rules. -/
def dependentCosts (year : ActivityYear) :=
  min year.deductionsIfForProfit
    (year.grossReceiptsLessCostOfGoodsSold - year.deductionsIrrespectiveOfProfit)

theorem independent_costs_not_capped (year : ActivityYear) :
    year.deductionsIrrespectiveOfProfit + dependentCosts year =
      max year.deductionsIrrespectiveOfProfit
        (min (year.deductionsIrrespectiveOfProfit + year.deductionsIfForProfit)
          year.grossReceiptsLessCostOfGoodsSold) := by
  unfold dependentCosts
  omega

structure Activity where
  individualOrS : Bool
  mainlyBreedingTrainingShowingOrRacingHorses : Bool
  /-- Consecutive closed taxable years, starting with the first year of activity. -/
  years : List ActivityYear
  yearIndex : Nat
  deductionAllowedUnder162Or212OneOrTwo : Bool
  secretaryEstablishesContrary : Bool
  validElectionUnderPrescribedTerms : Bool
  lastInitialReturnDueWithoutExtension : Option California.Date
  deriving Repr, ToJson, FromJson

def termYears (x : Activity) := if x.mainlyBreedingTrainingShowingOrRacingHorses then 7 else 5
def requiredProfits (x : Activity) := if x.mainlyBreedingTrainingShowingOrRacingHorses then 2 else 3
def earlyElection (x : Activity) :=
  x.validElectionUnderPrescribedTerms && x.yearIndex < termYears x
def periodEnd (x : Activity) :=
  if earlyElection x then termYears x else x.yearIndex + 1
def period (x : Activity) :=
  (x.years.take (periodEnd x)).drop (periodEnd x - termYears x)
def positiveYears (x : Activity) := ((period x).filter hasProfit).length
def tested (x : Activity) := periodEnd x ≤ x.years.length && x.yearIndex < x.years.length
def presumed (x : Activity) :=
  tested x && requiredProfits x ≤ positiveYears x && !x.secretaryEstablishesContrary
def restricted (x : Activity) :=
  x.individualOrS && tested x && !x.deductionAllowedUnder162Or212OneOrTwo && !presumed x

theorem loss_years_do_not_establish_hobby (x : Activity)
    (allow : x.deductionAllowedUnder162Or212OneOrTwo) :
    restricted x = false := by simp [restricted,allow]
theorem deferred_period (x : Activity) (early : earlyElection x) (openYear : x.years.length < termYears x) :
    presumed x = false ∧ restricted x = false := by
  simp [presumed,restricted,tested,periodEnd,early,Nat.not_le.mpr openYear]

def lastAssessmentFloor (x : Activity) : Effect :=
  match x.lastInitialReturnDueWithoutExtension with
  | none => .review "Obtain the unextended return due date for the last year of the elected period."
  | some d =>
    let floor := ISO.afterMonths d 24
    if d.valid && floor.valid then .date floor
    else .review "Verify the anniversary and the unextended return due date."

inductive ProfitQuestion where
  | profitActivity (facts : Activity)
  deriving Repr, ToJson, FromJson

def profitPlan : ProfitQuestion → Plan Effect
  | .profitActivity x =>
    let y := x.years[x.yearIndex]?.getD ⟨0,0,0⟩
    let defer := earlyElection x && x.years.length < termYears x
    let reached := tested x && requiredProfits x ≤ positiveYears x
    ⟨"US:183",[
    [clause (restricted x) False (.instruction "Disallow expenses outside subsection (b)."),
     clause (x.yearIndex ≥ x.years.length) False (.review "Supply the taxable year being tested.")],
    [clause (restricted x) False (.dollars (y.deductionsIrrespectiveOfProfit + dependentCosts y))],
    [clause (restricted x) False (.dollars y.deductionsIrrespectiveOfProfit)],
    [clause (restricted x) False (.dollars (dependentCosts y))],
    [clause (tested x ∧ ¬x.deductionAllowedUnder162Or212OneOrTwo) (presumed x)
        (.instruction "Activity not engaged in for profit.")],
    [clause (tested x) False (.count (positiveYears x)),
     clause reached x.secretaryEstablishesContrary (.instruction "Rebuttable presumption of profit motive.")],
    [clause defer False (.instruction "Await the close of the last year of the initial period before determining the presumption.")],
    [clause (earlyElection x ∧ reached) x.secretaryEstablishesContrary
        (.instruction "Apply the presumption to each year of the initial period.")],
    [clause x.validElectionUnderPrescribedTerms False (.instruction "Election subject to prescribed time, manner and conditions.")],
    [clause (earlyElection x) False (lastAssessmentFloor x),
     clause (earlyElection x) False (.instruction "Assessment of the attributable deficiency permitted through at least this date despite other bars.")]]⟩

abbrev activityProfitRule := readPlan profitPlan
theorem activityProfit_cases (k : String) (x : ProfitQuestion) (v : Judgments Effect) :
    resolve (activityProfitRule k) x = some v ↔ permits (activityProfitRule k) x v :=
  prescribed_effect _ _ _

def hobby (horses : Bool) : Activity :=
  let gain := ActivityYear.mk 5001 1000 4000
  let equal := ActivityYear.mk 5000 1000 4000
  ⟨true,horses,[gain,equal,equal,gain,equal,equal,⟨4000,500,7000⟩],6,false,false,false,none⟩

theorem two_gains_one_outside_normal_period :
    positiveYears (hobby false) = 1 ∧ positiveYears (hobby true) = 2 ∧
    restricted (hobby false) ∧ presumed (hobby true) ∧
    dependentCosts ⟨4000,500,7000⟩ = 3500 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
