import TaxLaw.HsaPlanEligibility

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

-- §223(b)(7) applies from the first month of Medicare entitlement onward,
-- including retroactive entitlement. An apparent later gap cannot undo it.
def monthlyPlans : List HealthMonth → List HSA.Plan
  | [] => []
  | month :: tail =>
      if month.medicareEntitlementByFirstDay then List.replicate (tail.length+1) .ineligible
      else accountCoverage month :: monthlyPlans tail

theorem entitlement_continues (m : HealthMonth) (tail : List HealthMonth)
    (entitled : m.medicareEntitlementByFirstDay) :
    ∀ plan ∈ monthlyPlans (m::tail), plan = .ineligible := by
  simp [monthlyPlans,entitled]

structure ContributionYear where
  ageAtClose : Nat
  claimableByAnother : Bool
  months : List HealthMonth
  /-- Nonrollover cash by or for the individual, excluding the next three fields. -/
  paidForYear : Nat
  archerMSA : Nat
  employer106d : Nat
  ira408d9 : Nat
  /-- Both spouses continuously eligible. Share only the household base. -/
  joint : Option Medical.Joint
  coverageAndAllocationEstablished : Bool
  firstFailure : Option California.Date
  becauseOfDeathOrDisability : Bool
  deriving Repr, ToJson, FromJson

def forContribution (c : ContributionYear) : HSA.Account :=
  ⟨monthlyPlans c.months,c.paidForYear,c.employer106d,0,0,0,0,0⟩

def consistentMonths (c : ContributionYear) :=
  c.months.length == 12 && c.coverageAndAllocationEstablished &&
  c.firstFailure.all (·.valid) &&
  c.joint.all fun j => Medical.wholeYear j && j.ageA == c.ageAtClose &&
    j.MSAa == c.archerMSA && (monthlyPlans c.months).all (· == j.fullYearEligibleA.coverage)

def actualLimit (c : ContributionYear) : Nat :=
  match c.joint with
  | some j => 12*(Medical.split j).1
  | none => HSA.ordinary c.ageAtClose (forContribution c) - 12*c.archerMSA

def adjustedLimit (c : ContributionYear) : Nat :=
  if c.claimableByAnother then 0
  else if c.joint.isSome then actualLimit c
  else HSA.maximum c.ageAtClose (forContribution c) - 12*c.archerMSA

def fundingTwelfths (c : ContributionYear) := 12*(c.employer106d+c.ira408d9)
def roomTwelfths (c : ContributionYear) := adjustedLimit c - fundingTwelfths c
def ownDeduction (c : ContributionYear) := min (12*c.paidForYear) (roomTwelfths c)
def lastMonthExposure (c : ContributionYear) :=
  min (adjustedLimit c) (12*c.paidForYear + fundingTwelfths c) - actualLimit c

theorem employer_and_ira_only_once (c : ContributionYear) :
    ownDeduction c + min (fundingTwelfths c) (adjustedLimit c) ≤ adjustedLimit c ∧
    ownDeduction c ≤ 12*c.paidForYear := by unfold ownDeduction roomTwelfths; omega
theorem claimable_has_no_deduction (c : ContributionYear) (claimable : c.claimableByAnother) :
    ownDeduction c = 0 ∧ lastMonthExposure c = 0 := by
  simp [ownDeduction,roomTwelfths,adjustedLimit,lastMonthExposure,claimable]
theorem exposure_only_on_actual_contribution (c : ContributionYear) :
    lastMonthExposure c ≤ adjustedLimit c - actualLimit c ∧
      (12*c.paidForYear + fundingTwelfths c ≤ actualLimit c → lastMonthExposure c = 0) := by
  unfold lastMonthExposure
  omega

def withinTest (c : ContributionYear) :=
  c.firstFailure.any fun t => t.valid && 20251201 ≤ t.stamp && t.stamp ≤ 20261231
def lastMonthCharge (c : ContributionYear) :=
  HSA.recapture (lastMonthExposure c) (withinTest c) c.becauseOfDeathOrDisability
def catchupSchedule (year : Nat) :=
  if year < 2004 then 0 else min 1000 (500 + 100*(year-2004))

def familyPlanDeductible (j : Medical.Joint) :=
  let a := j.fullYearEligibleA
  let b := j.fullYearEligibleB
  if a.coverage == .family && b.coverage == .family then min a.deductible b.deductible
  else if a.coverage == .family then a.deductible else b.deductible

def contributionRows (c : ContributionYear) (trust : Bool) : List (List (Norm Effect)) :=
  let ok := trust && consistentMonths c
  let plans := monthlyPlans c.months
  let any := plans.any (· != .ineligible)
  let jointFamily := c.joint.any Medical.family
  let spouse := fun (f : Medical.Joint → Nat) => (c.joint.map f).getD 0
  let last := plans.getLast?.any (· != .ineligible)
  let failed := withinTest c && lastMonthExposure c > 0
  let money := fun (test : Bool) n => [clause (ok ∧ test) False (Effect.dollars n)]
  let part := fun (test : Bool) n => [clause (ok ∧ test) False (Effect.fractionalDollars n 12)]
  let note := fun (test : Bool) text => [clause (ok ∧ test) False (Effect.instruction text)]
  [[clause (ok ∧ any) c.claimableByAnother (.fractionalDollars (ownDeduction c) 12),
    clause (¬ok) False (.review "Check HSA status, 12 months of coverage, spousal allocation and failure date.")],
   part any (adjustedLimit c),
   part true (HSA.ordinary c.ageAtClose (forContribution c)),
   part (plans.contains .individual) 4300,
   part (plans.contains .family || jointFamily) 8550,
   note (any && c.ageAtClose ≥ 55) "Increase the eligible monthly limits. Catch-up belongs to this spouse.",
   money (c.ageAtClose ≥ 55) (catchupSchedule 2025),
   part true (roomTwelfths c),
   [clause ok jointFamily (.dollars c.archerMSA)],
   money true c.employer106d,
   money true c.ira408d9,
   note jointFamily "Deduct the two MSA contributions once from the shared family base.",
   note jointFamily "Treat both eligible spouses as having family coverage.",
   money jointFamily (spouse familyPlanDeductible),
   money jointFamily 8550,
   money jointFamily (spouse Medical.shared),
   money jointFamily (spouse Medical.first),
   money c.claimableByAnother 0,
   note (c.months.any (·.medicareEntitlementByFirstDay)) "Zero limitation from the first entitlement month.",
   part last (lastMonthExposure c),
   note last "Eligible for the full year for the limitation calculation.",
   note last "Use the December plan for deemed coverage. Compare with the actual-month worksheet.",
   [clause (ok ∧ failed) c.becauseOfDeathOrDisability
     (.instruction "Include the additional contributions in the first failure year.")],
   [clause (ok ∧ failed) c.becauseOfDeathOrDisability (.dollars (lastMonthCharge c).1)],
   [clause (ok ∧ failed) c.becauseOfDeathOrDisability (.dollars (lastMonthCharge c).2)],
   note (failed && c.becauseOfDeathOrDisability) "Waive both inclusion and ten percent additional tax.",
   note last "Testing period runs December 1, 2025 through December 31, 2026."]

def onlyDecember (failure : California.Date) : ContributionYear :=
  ⟨55,false,List.replicate 11 (regularMonth false) ++ [regularMonth true],
   4800,0,500,0,none,true,some failure,false⟩

set_option maxRecDepth 40000 in
theorem testing_year_boundary :
    let c := onlyDecember ⟨2026,12,31⟩
    consistentMonths c ∧ ownDeduction c = 4800*12 ∧
    lastMonthExposure c = 11*5300 ∧ lastMonthCharge c = (4858,486) ∧
    lastMonthCharge {c with firstFailure := some ⟨2027,1,1⟩} = (0,0) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
