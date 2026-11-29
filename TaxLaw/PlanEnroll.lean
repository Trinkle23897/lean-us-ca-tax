import TaxLaw.PlanEntry

namespace TaxLaw.EmployeePlan
open Lean SourceReading
open California (Date)

-- SECURE 2.0 §101(c), first plan year starting in 2025.
-- Apply the employer-level exceptions to each adopter independently.
structure Enrollment where
  subject401kOrSalary403b : Bool
  simpleGovernmentOrChurch : Bool
  planEstablished : Date
  joinedMultiEmployer : Option Date
  businessAndPredecessorsSince : Date
  firstYearEndNormallyOverTen : Option Date
  planYearStart : Date
  eligible414w3WithWithdrawalsAndDefaultInvestment : Bool
  uniformInitialPercent : Nat
  annualOnePointOnFirstDay : Bool
  maximumPercent : Nat
  deriving Repr, ToJson, FromJson
def earlierPlan (q : Enrollment) :=
  q.planEstablished.stamp < 20221229 &&
    q.joinedMultiEmployer.all (fun d => d.stamp ≤ 20221229)
def oldAndLarge (q : Enrollment) :=
  (ISO.afterMonths q.businessAndPredecessorsSince 36).stamp ≤ q.planYearStart.stamp &&
  q.firstYearEndNormallyOverTen.any (fun d => (ISO.afterMonths d 12).stamp ≤ q.planYearStart.stamp)
def mandated (q : Enrollment) :=
  q.subject401kOrSalary403b && q.planYearStart.year ≥ 2025 &&
    !q.simpleGovernmentOrChurch && !earlierPlan q && oldAndLarge q
def terms (q : Enrollment) :=
  q.eligible414w3WithWithdrawalsAndDefaultInvestment &&
    3 ≤ q.uniformInitialPercent && q.uniformInitialPercent ≤ 10 &&
    q.annualOnePointOnFirstDay && 10 ≤ q.maximumPercent && q.maximumPercent ≤ 15
def normalRate (q : Enrollment) (completedYears : Nat) :=
  min (q.uniformInitialPercent + completedYears) q.maximumPercent
def automaticRate (q : Enrollment) (completedYears : Nat) (election : Option Nat) : Option Nat :=
  if mandated q && terms q then some (election.getD (normalRate q completedYears))
  else none
def automatic : Article "US:414A" :=
  ⟨checked (fun x => x.subject401kOrSalary403b && x.planYearStart.year ≥ 2025)
    (fun x => !mandated x) terms (fun _ => true)
    (fun x => if !mandated x then true else terms x) (fun _ _ => rfl)⟩

theorem employer_exception (x : Enrollment) (h : x.simpleGovernmentOrChurch || earlierPlan x || !oldAndLarge x) :
    mandated x = false := by simp_all [mandated]; grind
theorem elect_zero (x : Enrollment) (years : Nat) (req : mandated x) (ok : terms x) :
    automaticRate x years (some 0) = some 0 ∧
    normalRate x (years+1) = min (normalRate x years+1) x.maximumPercent := by
  simp [automaticRate,req,ok,normalRate]; omega

structure WorkerPlan where
  automaticPlan : Enrollment
  employeeElects : Option Nat
  completedParticipationYears : Nat
  coverageGroup : Coverage
  turns21ByEligibility : Bool
  eligibleYears1000 : Nat
  hoursInLastTwo : Nat × Nat
  employerCreditedVestingYears : Nat
  cliff : Bool
  normalRetirement : Bool
  accountsKeyAfterAdjustments : Nat
  allAccountsAfterAdjustments : Nat
  excludedTopHeavy : Bool
  nonKeyEntitledToMinimum : Bool
  minimumEnablesDB : Bool
  highestKeyContributionBP : Nat
  compensation : Nat
  ownerBPWithAttributionEitherYear : Nat
  previousCompensation : Nat
  topFifthElection : Bool
  inTopFifth : Bool
  exclusionsDatesCreditedPeriodsAggregationAndTestsConfirmed : Bool
  deriving Repr, ToJson, FromJson
structure Position where
  alreadyEstablishedException : Bool
  enrollmentRequired : Bool
  satisfies414A : Bool
  satisfiesCoverage : Bool
  qualifiesForDeferralEntry : Bool
  highlyCompensated : Bool
  electedOrMandatedPercent : Option Nat
  topHeavyPlan : Bool
  employerMinimum : Nat
  employerVestedAtLeastPercent : Nat
  deriving Repr, ToJson, DecidableEq

def requirements (x : WorkerPlan) : Except String Position := do
  let a := x.automaticPlan
  let c := x.coverageGroup
  if !x.exclusionsDatesCreditedPeriodsAggregationAndTestsConfirmed || !a.subject401kOrSalary403b ||
    !a.planYearStart.valid2025 || !a.planEstablished.valid ||
    !a.joinedMultiEmployer.all (fun d => d.valid && d.stamp ≥ a.planEstablished.stamp &&
      d.stamp ≤ a.planYearStart.stamp) ||
    !a.firstYearEndNormallyOverTen.all (fun d => d.valid && (ISO.afterMonths d 12).valid) ||
    !a.businessAndPredecessorsSince.valid || !(ISO.afterMonths a.businessAndPredecessorsSince 36).valid ||
    a.planEstablished.stamp > a.planYearStart.stamp || a.businessAndPredecessorsSince.stamp > a.planYearStart.stamp ||
    x.employeeElects.any (· > 100) || x.accountsKeyAfterAdjustments > x.allAccountsAfterAdjustments ||
    c.highBenefiting > c.highCompensated || c.othersBenefiting > c.otherEmployees then
    throw "Use ordinary private 401(k), credited service, coverage class, year-start applicability and per-employer plan facts. Resolve midyear changes and special participants separately."
  let eligible := employeeEligible x.turns21ByEligibility x.eligibleYears1000 x.hoursInLastTwo.1 x.hoursInLastTwo.2
  let heavy := topHeavy x.accountsKeyAfterAdjustments x.allAccountsAfterAdjustments x.excludedTopHeavy
  return ⟨earlierPlan a,mandated a,!mandated a || terms a,broadCoverage c,eligible,
    highPay x.ownerBPWithAttributionEitherYear x.previousCompensation x.topFifthElection x.inTopFifth,
    if eligible then automaticRate a x.completedParticipationYears x.employeeElects else none,heavy,
    minimumTop heavy x.nonKeyEntitledToMinimum x.minimumEnablesDB x.highestKeyContributionBP x.compensation,
    vested false heavy x.cliff false x.normalRetirement x.employerCreditedVestingYears⟩

def newAdopter (hours extra : Nat) (declined := false) : WorkerPlan :=
  let p : Enrollment := ⟨true,false,⟨2021,12,1⟩,some ⟨2023,1,1⟩,⟨2018,1,1⟩,
                          some ⟨2023,12,31⟩,⟨2025,1,1⟩,true,5,true,12⟩
  ⟨p,if declined then some 0 else none,0,⟨10,5,100,35,false,600,400⟩,true,0,(hours,500),
   2,false,false,600000+extra,1000000,false,hours ≥ 500,false,250,30000,0,30000,false,false,true⟩
def previousPlan : WorkerPlan :=
  let q := newAdopter 500 0
  {q with automaticPlan := {q.automaticPlan with joinedMultiEmployer := some ⟨2022,1,1⟩}}
end TaxLaw.EmployeePlan
