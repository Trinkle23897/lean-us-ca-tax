import TaxLaw.SupplementCollection

namespace TaxLaw.Supp
open Lean California SourceReading

structure Survey where
  year : Nat
  statutoryLevel : Nat
  averageLevel : Nat
  sumAbsoluteValueDifferences : Nat
  requiredAssessedTotal : Nat

def surveyPass (s : Survey) :=
  s.statutoryLevel > 0 && 100*s.averageLevel ≥ 95*s.statutoryLevel &&
    (s.year < 1996 || 1000*s.sumAbsoluteValueDifferences ≤ 75*s.requiredAssessedTotal)

structure Administrative where
  sampled : Survey
  certificationStillValid : Bool
  methodAdoptedAndDirected : Bool
  directAndAllowedA87Cents : Nat
  chapterReceiptsSince1987Cents : Nat

def allowance (a : Administrative) :=
  if surveyPass a.sampled && a.certificationStillValid && a.methodAdoptedAndDirected then
    min (a.chapterReceiptsSince1987Cents/20) a.directAndAllowedA87Cents else 0

def priority : Article "CA:75.60" :=
  ⟨direct (fun _ => true) (fun s => (allowance s,"Reserve first for administration only"))⟩
theorem both_limits (a : Administrative) :
    allowance a ≤ a.directAndAllowedA87Cents ∧ 20*allowance a ≤ a.chapterReceiptsSince1987Cents := by
  unfold allowance; split <;> omega

def firstAppropriation : Article "CA:75.65" :=
  ⟨direct (fun x : Nat × Date × Bool × Nat × Nat =>
      x.1 == 1983 && x.2.1.stamp ≤ 19840115 && x.2.2.1)
    (fun x => (10075490,x.2.2.2.1-x.2.2.2.2,19840301,19840415))⟩
def notReimbursable : Article "CA:75.66" :=
  ⟨direct (fun provided7565 : Bool => !provided7565)
    (fun _ => "No further appropriation intended or reimbursement required by chapter")⟩

structure District where
  attendance : Nat
  multicountyNotControl : Bool
  priorExcessTaxSchool : Bool

def counted (x : District) :=
  if x.multicountyNotControl || x.priorExcessTaxSchool then 0 else x.attendance

structure Allocations where
  fiscalStart : Nat
  population : Nat
  periodClose : Date
  basicAfter7560 : Nat
  hsc33670 : Nat
  entityFactorsCommonDenominator : Nat
  entityWeights : List Nat
  schoolDistricts : List District
  debtLeviesByFund : List Nat

def moneyShare (pool denominator : Nat) (weights : List Nat) :=
  weights.map (fun w => (pool*w,denominator))

/-- Amounts are exact numerator/denominator pairs before county rounding. -/
def allocation (s : Allocations) : Option (List (Nat × Nat) × List (Nat × Nat)) := do
  let cap := s.entityFactorsCommonDenominator
  let entities := s.entityWeights.sum
  let schools := s.schoolDistricts.map counted
  let total := schools.sum
  let pool := s.basicAfter7560-s.hsc33670
  if cap = 0 || entities > cap || (total = 0 && entities = 0) || s.hsc33670 > s.basicAfter7560 then none
  else if total = 0 then
    some (moneyShare pool entities s.entityWeights,moneyShare 0 1 schools)
  else some (moneyShare pool cap s.entityWeights,moneyShare (pool*(cap-entities)) (total*cap) schools)

def localRevenue : Article "CA:75.70" :=
  ⟨direct (fun x => x.fiscalStart ≥ 1985 && (allocation x).isSome)
     (fun x => (x.hsc33670,allocation x,x.debtLeviesByFund,Statute.plusDays 30 x.periodClose,
                x.population ≤ 500000))⟩
def independentDistrict : Article "CA:75.71" :=
  ⟨direct (fun districtAndCountyBoard : Bool × Bool => districtAndCountyBoard.1 && !districtAndCountyBoard.2)
    (fun _ => "Pay directly without §98.6 reduction")⟩
def accessoryCharges : Article "CA:75.72" :=
  ⟨direct (fun supplementalDelinquency : Bool => supplementalDelinquency)
            (fun _ => "Penalties costs and other charges distributed under Part 8 §4651 ff.")⟩
def inception : Article "CA:75.80" :=
  ⟨direct (fun x : Date × Subject => x.1.valid && x.2.taxableEvent) (fun x => decide (x.1.stamp ≥ 19830701))⟩

theorem no_school_counts :
    allocation ⟨2025,500000,⟨2025,12,31⟩,51000,1000,10,[2,3],[⟨100,false,true⟩],[]⟩ =
      some ([(100000,5),(150000,5)],[(0,1)]) := by decide +kernel

end TaxLaw.Supp
