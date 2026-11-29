import TaxLaw.ProfitSharing

namespace TaxLaw.EmployeePlan
open Lean SourceReading

-- §§406(d),407(d). Deemed employment is confined to the pension
-- rules. The §404 deduction shifts to the actual employer.
structure Abroad where
  plan401aOr403a : Bool
  citizenOrResident : Bool
  planNamesClass : Bool
  otherFundedEmployer : Bool
  foreignAffiliateAmericanEmployerWith3121l : Bool
  domesticParentAndSubsidiary : Bool
  votingInterestBP : Nat
  threeYearGross : Nat
  foreignSource : Nat
  activeBusiness : Nat
  reasonableExpectationFirstIncomeYear : Bool
  allowedIfDomesticEmployee : Nat
  deriving Repr, ToJson, FromJson
def treatedEmployee (a : Abroad) :=
  a.plan401aOr403a && a.citizenOrResident && a.planNamesClass && !a.otherFundedEmployer
def deemedForeign (a : Abroad) := treatedEmployee a && a.foreignAffiliateAmericanEmployerWith3121l
def deemedDomestic (a : Abroad) :=
  treatedEmployee a && a.domesticParentAndSubsidiary && a.votingInterestBP ≥ 8000 &&
  (if a.threeYearGross == 0 then a.reasonableExpectationFirstIncomeYear
   else a.foreignSource*100 ≥ 95*a.threeYearGross && a.activeBusiness*100 ≥ 90*a.threeYearGross)
def deductionPair (a : Abroad) := (0,a.allowedIfDomesticEmployee)
def foreignEmployee : Article "US:406" := ⟨direct deemedForeign deductionPair⟩
def domesticEmployee : Article "US:407" := ⟨direct deemedDomestic deductionPair⟩

theorem already_funded (q : Abroad) (h : q.otherFundedEmployer) :
    deemedForeign q = false ∧ deemedDomestic q = false := by
  simp [deemedForeign,deemedDomestic,treatedEmployee,h]

structure ForeignAccount where
  exclusive : Bool
  elected : Bool
  totalThisYear : Nat
  servicesNRAExempt : Nat
  usCumulative : Nat
  foreignCumulative : Nat
  deductedPrior : Nat
  deriving Repr, ToJson, FromJson
def eligibleForeignPlan (x : ForeignAccount) :=
  x.exclusive && x.elected && x.totalThisYear > 0 &&
    10*x.servicesNRAExempt ≥ 9*x.totalThisYear && x.servicesNRAExempt ≤ x.totalThisYear
def eligibleService (usCitizenResidentHighComp domesticServiceTaxable within404a5 : Bool) :=
  within404a5 || !(usCitizenResidentHighComp || domesticServiceTaxable)
def cumulative (x : ForeignAccount) :=
  min x.usCumulative x.foreignCumulative-x.deductedPrior
def deductibleOverseas : Article "US:404A" :=
  ⟨direct (fun x => eligibleForeignPlan x && x.deductedPrior ≤ min x.usCumulative x.foreignCumulative)
    cumulative⟩

theorem cumulative_foreign_limit (x : ForeignAccount) (h : x.deductedPrior ≤ min x.usCumulative x.foreignCumulative) :
    cumulative x + x.deductedPrior = min x.usCumulative x.foreignCumulative := by unfold cumulative; omega

inductive Pool where
  | currentMaintainers | currentSameComputation | currentAndFormerParties
  | allParticipants | separateReview
  deriving DecidableEq, Repr, ToJson
inductive Purpose where
  | entry | coverage | nondiscrimination | terminationVesting | otherVesting | exclusiveBenefit
def unit (collective : Bool) : Purpose → Pool
  | .entry => if collective then .currentSameComputation else .currentMaintainers
  | .coverage | .nondiscrimination => if collective then .currentSameComputation else .separateReview
  | .terminationVesting => if collective then .currentSameComputation else .currentMaintainers
  | .otherVesting => if collective then .currentAndFormerParties else .currentMaintainers
  | .exclusiveBenefit => .allParticipants
def manyEmployers : Article "US:413" :=
  ⟨direct (fun _ => true) (fun p : Bool × Purpose => unit p.1 p.2)⟩

-- §§401(k)(3),401(m)(2),4979(f) for plan years ending 2025.
-- Input is the appropriate *group average of individual percentages*.
def passes (high ordinary : Nat) :=
  high*4 ≤ ordinary*5 || (high ≤ 2*ordinary && high ≤ ordinary+200)
def maxTestBP (ordinary : Nat) := max (ordinary*5/4) (min (2*ordinary) (ordinary+200))
theorem actual_percentage (high ordinary : Nat) :
    passes high ordinary ↔ high ≤ maxTestBP ordinary := by
  simp only [passes,maxTestBP,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]; omega

structure Testing where
  highAverageBP : Nat
  otherAverageBP : Nat
  excess : Nat
  excessAggregate : Nat
  distributedWithEarningsOrForfeited : Nat
  day : California.Date
  eligibleAutomaticExtension : Bool
  yearEndCalendarAllExcessAndTimelinessEstablished : Bool
  deriving Repr, ToJson, FromJson

structure Failure where
  passesTest : Bool
  maximumHighBP : Nat
  ordinaryDeadline : California.Date
  excessRemedied : Nat
  federalEmployerChargeCents : Nat
  deriving DecidableEq, Repr, ToJson
def failures (t : Testing) : Failure :=
  let deadline : California.Date := if t.eligibleAutomaticExtension then ⟨2026,6,30⟩ else ⟨2026,3,15⟩
  let total := t.excess+t.excessAggregate
  let timely := t.day.stamp ≤ deadline.stamp
  let noTax := if timely then min total t.distributedWithEarningsOrForfeited else 0
  ⟨passes t.highAverageBP t.otherAverageBP,maxTestBP t.otherAverageBP,deadline,noTax,(total-noTax)*10⟩
def corrections : Article "US:4979" :=
  ⟨direct (fun x => x.yearEndCalendarAllExcessAndTimelinessEstablished) failures⟩
def assessment (t : Testing) : Except String Failure :=
  if t.yearEndCalendarAllExcessAndTimelinessEstablished && t.day.valid && t.day.year ≥ 2025 &&
    t.day.stamp != 20260316 && t.distributedWithEarningsOrForfeited ≤ t.excess + t.excessAggregate then
    .ok (failures t)
  else .error "Verify assessment base, distribution of allocable earnings or forfeiture, eligible coverage and any §7503 extension."

def adp (auto : Bool) : Testing := ⟨510,300,2000,3000,4000,⟨2026,5,3⟩,auto,true⟩
end TaxLaw.EmployeePlan
