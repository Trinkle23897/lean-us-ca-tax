import TaxLaw.Multiemployer

namespace TaxLaw.EmployeePlan
open Lean SourceReading

-- §4980H. Previous year decides employer size. Service and
-- eligibility in each current month decide the *separate* payment.
structure Workforce where
  fullTimeAfterExclusions : Nat
  otherHoursForEachAfterExclusions : List Nat
  deriving Repr, ToJson, FromJson
def equivalents120 (m : Workforce) :=
  120*m.fullTimeAfterExclusions + (m.otherHoursForEachAfterExclusions.map (min 120)).sum
def averagePeople (prior : List Workforce) :=
  (prior.map equivalents120).sum / 1440

structure CoveredMonth where
  subjectFullTime : Nat
  offeredMECIncludingDependents : Nat
  certifiedPTC : Nat
  assessedForInsufficientOfferAfterAllSafeHarbors : Nat
  allocatedShareOfThirty : Nat
  deriving Repr, ToJson, FromJson
def enough (m : CoveredMonth) :=
  100*m.offeredMECIncludingDependents ≥ 95*m.subjectFullTime ||
    m.subjectFullTime-m.offeredMECIncludingDependents ≤ 5
def upper (m : CoveredMonth) := 2900*(m.subjectFullTime-m.allocatedShareOfThirty)
def monthAmounts (ale : Bool) (m : CoveredMonth) : Nat × Nat :=
  if !ale || m.certifiedPTC == 0 then (0,0) else
    if enough m then (0,min (4350*m.assessedForInsufficientOfferAfterAllSafeHarbors) (upper m))
    else (upper m,0)
theorem exclusive_monthly_ceiling (m : CoveredMonth) (ale : Bool) :
    let (a,b) := monthAmounts ale m
    (a = 0 ∨ b = 0) ∧ a+b ≤ upper m ∧ (m.certifiedPTC = 0 → a+b = 0) := by
  unfold monthAmounts; split <;> grind

structure CoverageYear where
  entireGroupPrior : List Workforce
  seasonalExcessOnly : Bool
  daysExceedingFifty : Nat
  fourMonthsEquivalent : Bool
  thisMemberCurrent : List CoveredMonth
  allTwelvePeriodsExclusionsPTCandAssessmentsEstablished : Bool
  deriving Repr, ToJson, FromJson
def seasonal (x : CoverageYear) :=
  x.seasonalExcessOnly && x.daysExceedingFifty > 0 &&
    (x.daysExceedingFifty ≤ 120 || x.fourMonthsEquivalent)
def large (x : CoverageYear) :=
  averagePeople x.entireGroupPrior ≥ 50 && !seasonal x
structure CoverageCost where
  equivalentEmployeesPrior : Nat
  eligibleSeasonalException : Bool
  isLarge : Bool
  monthsBelowOfferThreshold : Nat
  paymentATimesTwelve : Nat
  paymentBTimesTwelve : Nat
  totalEstimateCents : Nat
  deriving Repr, DecidableEq, ToJson
def assessmentYear (x : CoverageYear) : CoverageCost :=
  let l := large x
  let charges := x.thisMemberCurrent.map (monthAmounts l)
  let u := (charges.map Prod.fst).sum
  let v := (charges.map Prod.snd).sum
  ⟨averagePeople x.entireGroupPrior,seasonal x,l,(x.thisMemberCurrent.filter fun m => !enough m).length,
   u,v,((u+v)*100+6)/12⟩
def sharedResponsibility : Article "US:4980H" :=
  ⟨direct large assessmentYear⟩
theorem a_requires_credit (m : CoveredMonth) (h : (monthAmounts true m).1 > 0) :
    m.certifiedPTC > 0 ∧ m.offeredMECIncludingDependents+5 < m.subjectFullTime := by
  simp [monthAmounts,enough] at h; grind
def coverageAssessment (q : CoverageYear) : Except String CoverageCost := do
  if !q.allTwelvePeriodsExclusionsPTCandAssessmentsEstablished ||
    q.entireGroupPrior.length != 12 || q.thisMemberCurrent.length != 12 ||
    q.daysExceedingFifty > 366 || (q.fourMonthsEquivalent && q.daysExceedingFifty > 124) ||
    !q.thisMemberCurrent.all (fun m =>
      m.offeredMECIncludingDependents ≤ m.subjectFullTime &&
      m.assessedForInsufficientOfferAfterAllSafeHarbors ≤ m.certifiedPTC &&
      m.certifiedPTC ≤ m.subjectFullTime && m.allocatedShareOfThirty ≤ 30) then
    throw "Use continuing ALE group, twelve 2024 and 2025 months, certified exclusions, seasonal counts, affordability and minimum value, member shares and no transition exceptions."
  return assessmentYear q
def coverWorkers (partHours gap credit : Nat) : CoverageYear :=
  ⟨List.replicate 12 ⟨48,[120,partHours]⟩,false,0,false,
    List.replicate 12 ⟨55,55-gap,credit,credit,30⟩,true⟩
end TaxLaw.EmployeePlan
