import TaxLaw.FoundationSpending

namespace TaxLaw.CharityDuty
open Lean SourceReading

-- §§70415(c), 70416(b) of PL 119-21. Calendar years 2025 or 2026.
-- The later year is solely a comparator supplied its own basis.
structure School where
  eligiblePrivate : Bool
  tuitionPayingDailyAverage : Nat
  tuitionPayingInUS : Nat
  allStudentsAveraged : Nat
  coveredAssetsPriorEnd : Nat
  netInvestmentFor2025 : Nat
  netInvestmentFor2026 : Nat
  basisAffiliatesAndFTEEstablished : Bool
  deriving Repr, FromJson, ToJson

def endowmentBP (later : Bool) (x : School) :=
  let a := x.coveredAssetsPriorEnd
  let n := x.allStudentsAveraged
  if !x.eligiblePrivate || x.tuitionPayingDailyAverage < (if later then 3000 else 500) ||
     2*x.tuitionPayingInUS ≤ x.tuitionPayingDailyAverage || a < 500000*n then 0
  else if !later || a ≤ 750000*n then 140
  else if a ≤ 2000000*n then 400 else 800

structure Years where
  rateBP2025 : Nat
  levy2025 : Nat
  comparatorRateBP2026 : Nat
  conditionalLevy2026 : Nat
  deriving Repr, ToJson, DecidableEq

def tuitionSummary (a : School) : Years :=
  let before := endowmentBP false a
  let revised := endowmentBP true a
  ⟨before,DRD.ratio before 10000 a.netInvestmentFor2025,
    revised,DRD.ratio revised 10000 a.netInvestmentFor2026⟩
def schoolReady (s : School) :=
  s.basisAffiliatesAndFTEEstablished && s.tuitionPayingInUS ≤ s.tuitionPayingDailyAverage &&
    s.tuitionPayingDailyAverage ≤ s.allStudentsAveraged
def schoolCheck (q : School) : Except String Years :=
  if schoolReady q then .ok (tuitionSummary q)
  else .error "Separate asset exclusions, affiliate treatment, applicable student counts and NII under each law. Whole full-time equivalents only."
def academicLevy : Article "US:4968" := ⟨direct schoolReady tuitionSummary⟩

def campus (paying : Nat) (value := 6000000001) : School :=
  ⟨true,paying,paying,3000,value,150000000,150000000,true⟩
theorem year_switch :
    tuitionSummary (campus 2999) = ⟨140,2100000,0,0⟩ ∧
    tuitionSummary (campus 3000 6000000000) = ⟨140,2100000,400,6000000⟩ ∧
    tuitionSummary (campus 3000) = ⟨140,2100000,800,12000000⟩ := by decide +kernel

structure Compensation where
  applicableOrganizationEmployeeAfter2016 : Bool
  oneOfFiveHighestIn2025 : Bool
  coveredEarlierIncludingPredecessor : Bool
  priorToSeparationRemunerationIncluding457f : Nat
  medicalServicesOrDesignatedRothInPriorFigure : Nat
  separationSinglePayment : Nat
  pvSeparation : Nat
  qualifiedToCountForParachute : Bool
  baseAmount : Nat
  coveredCompensationNoMultipleEmployersOr162mOverlap : Bool
  deriving Repr, ToJson, FromJson

def employee (later : Bool) (p : Compensation) :=
  p.applicableOrganizationEmployeeAfter2016 &&
    (later || p.oneOfFiveHighestIn2025 || p.coveredEarlierIncludingPredecessor)
def excessParachute (e : Compensation) :=
  if e.qualifiedToCountForParachute && e.pvSeparation ≥ 3*e.baseAmount
    then e.separationSinglePayment-e.baseAmount else 0
def wages (q : Compensation) :=
  q.priorToSeparationRemunerationIncluding457f-q.medicalServicesOrDesignatedRothInPriorFigure +
    (q.separationSinglePayment-excessParachute q)
def employerCost (later : Bool) (d : Compensation) :=
  if employee later d then DRD.ratio 21 100 ((wages d-1000000)+excessParachute d) else 0
def reviewed (p : Compensation) :=
  p.coveredCompensationNoMultipleEmployersOr162mOverlap &&
  p.medicalServicesOrDesignatedRothInPriorFigure ≤ p.priorToSeparationRemunerationIncluding457f &&
  (p.separationSinglePayment == 0 || (p.qualifiedToCountForParachute && p.baseAmount > 0 &&
    p.pvSeparation ≤ p.separationSinglePayment))
structure Personnel where
  covered2025 : Bool
  coveredComparator : Bool
  remuneration : Nat
  parachuteExcess : Nat
  levyEmployer2025 : Nat
  conditionalLevy2026 : Nat
  deriving Repr, ToJson, DecidableEq
def employees (t : Compensation) : Personnel :=
  ⟨employee false t,employee true t,wages t,excessParachute t,employerCost false t,employerCost true t⟩
def payCheck (t : Compensation) : Except String Personnel :=
  if reviewed t then .ok (employees t)
  else .error "One employee and employer, no related remuneration. Establish present value, single separation payment, exclusions and prior rank."
def salaries : Article "US:4960" := ⟨direct reviewed employees⟩

theorem charge_once (p : Compensation) :
    wages p + excessParachute p =
      (p.priorToSeparationRemunerationIncluding457f-p.medicalServicesOrDesignatedRothInPriorFigure) +
      p.separationSinglePayment := by
  simp only [wages,excessParachute]; split <;> omega

def leaving (cash : Nat) (prior := true) : Compensation :=
  ⟨true,false,prior,530000,80000,cash,cash,true,200000,true⟩
theorem covered_and_departing :
    employerCost false (leaving 599999) = 10500 ∧
    employerCost false (leaving 600000) = 84000 ∧
    employerCost false (leaving 600000 false) = 0 ∧
    employerCost true (leaving 600000 false) = 84000 := by decide +kernel

end TaxLaw.CharityDuty
