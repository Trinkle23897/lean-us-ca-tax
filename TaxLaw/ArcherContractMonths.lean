import TaxLaw.MedicalSavingsCutoff
import TaxLaw.HealthDeductionsByMonth

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Medical (Month)
inductive AncillaryMSA where
  | none | workers | tort | property | comparableLiability | disease | fixedHospital
  | accidentDisabilityDentalVisionLTC | duplicativeRegularCoverage
  deriving Repr, BEq, ToJson, FromJson

structure MsaYear where
  year : Nat
  trust : HsaTrust
  census : MsaCensus
  lastFullYearAverage : Option Nat := none
  penultimateYearAverage : Option Nat := none
  startupExpectedAverage : Nat := 51
  smallAfter1996UnderOrdinaryTest : Bool := false
  depositedWhenSmall : Bool := false
  greatestAverageAfter1996 : Nat := 0
  employeeStayedSinceExcludibleSmallDeposit : Bool := false
  maintainsEmployerCoverage : Bool
  eligibleCompensation : Nat
  months : List Month
  -- Other spouse's competing family deductible, if any, per month.
  otherFamilyPlan : List (Option Nat) := []
  familyShareBP : Nat := 5000
  married : Bool := false
  firstMedicareMonth : Nat := 13
  excludedForCoveredSpouse : Nat := 0
  excludedEmployer : Nat := 0
  dependent : Bool := false
  ordinaryCashByDeadline : Nat
  otherPlan : AncillaryMSA := .none
  predominantlyIncidentalOnly : Bool := false
  preventiveRequiredByState : Bool := false
  deriving Repr, ToJson, FromJson

namespace MsaYear
def smallNow (q : MsaYear) :=
  if q.lastFullYearAverage.isNone then decide (q.startupExpectedAverage≤50) else
   q.lastFullYearAverage.any (·≤50) || q.penultimateYearAverage.any (·≤50)

def growing (q : MsaYear) :=
  q.smallAfter1996UnderOrdinaryTest && q.depositedWhenSmall && q.greatestAverageAfter1996≤200

def qualifies (q : MsaYear) :=
  if q.maintainsEmployerCoverage then q.smallNow || q.growing || q.employeeStayedSinceExcludibleSmallDeposit
  else q.census.selfEmployed

def employer (q : MsaYear) := q.excludedEmployer+q.excludedForCoveredSpouse

def bounds (y : Nat) (family : Bool) : Nat × Nat × Nat :=
  match y,family with
  | 2025,false => (2850,4300,5700)
  | 2025,true => (5700,8550,10500)
  | 2026,false => (2900,4400,5850)
  | 2026,true => (5850,8750,10700)
  | _,_ => (0,0,0)

def valid (q : MsaYear) :=
  (q.year==2025 || q.year==2026) && q.months.length==12 && q.familyShareBP≤10000 &&
  (q.otherFamilyPlan.isEmpty || (q.married && q.otherFamilyPlan.length==12 &&
    q.otherFamilyPlan.all (fun n => n.all (fun a =>
      (bounds q.year true).1≤a && a≤(bounds q.year true).2.1)))) &&
     q.firstMedicareMonth≥1 && q.firstMedicareMonth≤13

def plan (q : MsaYear) (m : Month) :=
  let (lo,hi,oop) := bounds q.year (m.coverage== HSA.Plan.family)
  m.otherPlanTestsSatisfied && !q.predominantlyIncidentalOnly &&
  !m.medicareOrDisqualifyingCoverage && q.otherPlan != AncillaryMSA.duplicativeRegularCoverage &&
  m.coverage != HSA.Plan.ineligible && lo≤m.deductible && m.deductible≤hi && m.maximumOOP≤oop

def monthPlan (q : MsaYear) (i : Nat) := q.months[i]?.getD ⟨.ineligible,0,0,false,false⟩
def otherDeductible (q : MsaYear) (i : Nat) := q.otherFamilyPlan[i]?.getD none

def family (q : MsaYear) (i : Nat) :=
  (q.monthPlan i).coverage== HSA.Plan.family || (q.otherDeductible i).isSome

def deductible (q : MsaYear) (i : Nat) :=
  let m := q.monthPlan i
  match q.otherDeductible i with
  | none => m.deductible
  | some d => if m.coverage== HSA.Plan.family then min d m.deductible else d

def entitlement (q : MsaYear) (i : Nat) :=
  i<12 && i+1<q.firstMedicareMonth && q.census.admission && q.qualifies && q.plan (q.monthPlan i)

def monthly (q : MsaYear) (i : Nat) :=
  let share := if q.family i && q.married then q.familyShareBP else 10000
  if q.entitlement i then q.deductible i*(if q.family i then 75 else 65)*share else 0

def capacity (q : MsaYear) := ((List.range 12).map q.monthly).sum

def personal (q : MsaYear) : Option Nat :=
  if !q.valid || !qualifiedTrust q.trust then none
  else if q.dependent || q.employer>0 then some 0
  else some (min q.ordinaryCashByDeadline (min q.eligibleCompensation (q.capacity/12000000)))

def firstLines (q : MsaYear) (i : Nat) : List EstimateLine :=
  let m := q.monthPlan i
  let ok := q.valid && i<12
  let eligible := ok && q.entitlement i
  let family := q.family i
  let spouses := eligible && q.married && family
  let month := fractionLine eligible (q.monthly i) 12000000
  let em := q.maintainsEmployerCoverage
  let t := metTest
  let k := fun tag => t (q.otherPlan==tag)
  let barred := m.medicareOrDisqualifyingCoverage || q.otherPlan== AncillaryMSA.duplicativeRegularCoverage
  let liability := [AncillaryMSA.workers,.tort,.property,.comparableLiability].contains q.otherPlan
  let insurance := liability || q.otherPlan== .disease || q.otherPlan== .fixedHospital
  let other := q.otherPlan== .accidentDisabilityDentalVisionLTC
  let b := bounds q.year (m.coverage== HSA.Plan.family)
  let limit := fun y => baseLine y b.1 ++ baseLine y b.2.1
  [knownDollars q.personal ++ missingEstimate q.personal.isNone "Supply valid plans and a qualifying trust.",
   fractionLine q.valid q.capacity 12000000,month,
   rateAtRow (eligible && !family) 65 100,rateAtRow (eligible && family) 75 100,
   t spouses,baseLine spouses (q.deductible i),rateAtRow spouses q.familyShareBP 10000,
   baseLine (em && ok) q.eligibleCompensation,baseLine (!em && ok) q.eligibleCompensation,
   taxLine ok "Disregard community property.",baseLine (q.employer>0) 0,t (q.excludedEmployer>0),
   t (q.excludedForCoveredSpouse>0),t q.dependent,baseLine (ok && i+1≥q.firstMedicareMonth) 0,
   t eligible,t eligible,t (ok && q.plan m),t (ok && !barred),t barred,t barred,
   t (em && q.qualifies),t (!em && q.qualifies),t (insurance || other),t insurance,t other,
   t q.employeeStayedSinceExcludibleSmallDeposit,t q.depositedWhenSmall,
   t q.employeeStayedSinceExcludibleSmallDeposit,t (em && q.qualifies),t q.census.admission,
   t (ok && q.plan m),limit (ok && m.coverage== HSA.Plan.individual),limit (ok && m.coverage== HSA.Plan.family),
   t (ok && m.maximumOOP≤b.2.2),baseLine (ok && m.coverage== HSA.Plan.individual) b.2.2,
   baseLine (ok && m.coverage== HSA.Plan.family) b.2.2,t q.predominantlyIncidentalOnly,t q.preventiveRequiredByState,
   t insurance,t liability,k .workers,k .tort,k .property,k .comparableLiability,k .disease,k .fixedHospital,
   t (q.smallNow || q.growing),numbers q.lastFullYearAverage.isNone q.startupExpectedAverage,
   t q.growing,t q.smallAfter1996UnderOrdinaryTest,t q.depositedWhenSmall,t (q.greatestAverageAfter1996≤200),
   taxLine em "Count §414 group together.",taxLine em "Include predecessor employers.",t family]
end MsaYear

theorem no_deduction_with_covered_spouse (q : MsaYear) (d : Nat)
    (e : q.excludedForCoveredSpouse>0) (h : q.personal=some d) : d=0 := by
  have a : q.employer>0 := by unfold MsaYear.employer; omega
  simp [MsaYear.personal,a] at h
  grind

end TaxLaw.IncomeDeductionsLaw
