import TaxLaw.ConditionsForFundingRelief
import TaxLaw.SharedPlans

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan

structure PooledAdministrator where
  designatedForAllAdministrativeDuties : Bool
  registeredAndDisclosedBeforeOperation : Bool
  acknowledgedInWriting : Bool
  ensuresBonding : Bool
  secretarySetsAsideAfterDeficientPerformance : Bool
  deriving Repr, ToJson, FromJson

def properPlanProvider (p : PooledAdministrator) :=
  p.designatedForAllAdministrativeDuties && p.registeredAndDisclosedBeforeOperation &&
    p.acknowledgedInWriting && p.ensuresBonding

structure EmployerPool where
  collectiveLaborFinding : Bool
  professionalIncluded : Bool
  csec : Bool
  moreThanOneMaintainer : Bool
  yearEstablished : Nat
  validElectionSeparate : Bool
  contributionsAtLeastSeparateEach : Bool
  reasonableAnticipated : Nat
  combinedLimit404 : Nat
  dc : Bool
  commonInterestBeyondPlan : Bool
  provider : Option PooledAdministrator
  failureByMember : Bool
  transferOrAuthorizedRetention : Bool
  liabilityAssignedToEmployer : Bool
  deriving Repr, ToJson, FromJson

def inMultiplePlan (x : EmployerPool) :=
  !x.collectiveLaborFinding && !x.csec && x.moreThanOneMaintainer

def separatePoolDeduction (x : EmployerPool) :=
  inMultiplePlan x && (1988 < x.yearEstablished || x.validElectionSeparate)

def separatePoolFunding (x : EmployerPool) :=
  separatePoolDeduction x && !x.contributionsAtLeastSeparateEach

def isolatePlanFailure (x : EmployerPool) :=
  inMultiplePlan x && x.dc && x.transferOrAuthorizedRetention && x.liabilityAssignedToEmployer &&
    (x.commonInterestBeyondPlan ||
      x.provider.any (fun p => properPlanProvider p && !p.secretarySetsAsideAfterDeficientPerformance))

def sharedBenefitUnit (x : EmployerPool) (purpose : EmployeePlan.Purpose) :=
  let c := x.collectiveLaborFinding && !x.csec
  let suspended := c && x.professionalIncluded
  match purpose with
  | .terminationVesting | .nondiscrimination | .coverage =>
    if suspended then Pool.separateReview else unit c purpose
  | _ => unit c purpose

def explainUnit : Pool → String
  | .currentMaintainers => "Treat maintaining employers as one."
  | .currentSameComputation => "Combine bargaining parties subject to same benefit formula."
  | .currentAndFormerParties => "Combine current and former bargaining parties."
  | .allParticipants => "Treat all participants as employed by one employer."
  | .separateReview => "Test outside the pooled rule."

def sharedPlanRows (x : EmployerPool) : List Finding :=
  let c := x.collectiveLaborFinding && !x.csec
  let m := inMultiplePlan x
  let overlap := m || x.csec
  let g := m && x.dc
  let eligible := isolatePlanFailure x
  let admin := g && x.provider.isSome
  let pooled := instructionIf admin
  let provider := instructionIf g
  let unitRule := fun b why => instructionIf b (explainUnit (sharedBenefitUnit x why))
  let sep := separatePoolDeduction x
  let funding := if separatePoolFunding x then "Separate §412 requirement." else "Combined §412 requirement."
  let combined := fun (b : Bool) => amountIf b x.combinedLimit404 ++
    instructionIf (b && x.reasonableAnticipated ≤ x.combinedLimit404) "Within §404 limit on anticipated contributions." ++
    reviewIf (b && x.reasonableAnticipated > x.combinedLimit404) "Allocate nondeductible amount by regulations."
  [instructionIf c "Collective bargaining rules apply.",
   instructionIf c "Labor Department finding required.",
   instructionIf c "Include each plan trust.",
   instructionIf c "Special rules supersede otherwise applicable provisions.",
   unitRule c .entry ++ unitRule c .coverage,
   unitRule c .nondiscrimination ++ unitRule c .terminationVesting,
   unitRule c .exclusiveBenefit,
   unitRule c .otherVesting ++ instructionIf c "Apply statutory break rules.",
   instructionIf c funding,
   instructionIf c "Reasonable §4971 assignment under regulations.",
   instructionIf c "First allocate by delinquency.",
   instructionIf c "Then by contribution liability.",
   instructionIf c "Exclude ERISA withdrawal liability also for §4971(e).",
   combined c,
   instructionIf c "Representative employees included if representative satisfies §§401(a)(4) and 410.",
   instructionIf (c && x.professionalIncluded) "Limit participation pooling to §410(a). No pooled discrimination or termination test.",
   instructionIf m "Multiple employer rules apply.",
   unitRule overlap .entry,
   unitRule overlap .exclusiveBenefit,
   unitRule overlap .otherVesting,
   instructionIf sep funding,
   instructionIf (m && x.yearEstablished ≤ 1988) funding ++ instructionIf (m && x.validElectionSeparate) "Election by end of first plan year following 1988 Act. Consent required to revoke.",
   instructionIf overlap "Allocate §4971 liability reasonably.",
   instructionIf overlap "First by delinquency.",
   instructionIf overlap "Then by contribution liability.",
   instructionIf sep "Determine §404 limits separately.",
   instructionIf (m && !sep) "Earlier nonelecting plan combines participants.",
   combined (m && !sep),
   instructionIf m "Reasonable regulation-consistent allocations among employers.",
   instructionIf sep "Assign withdrawal-basis assets and liabilities.",
   instructionIf x.csec "Special cooperative and charity plan rules prevail.",
   instructionIf x.csec funding,
   instructionIf x.csec "Apply multiple-employer entry, exclusive benefit, vesting and §4971 rules.",
   combined x.csec,
   instructionIf x.csec "Reasonable regulation-consistent allocations.",
   provider "Multiple employer defined contribution plan.",
   instructionIf (g && x.commonInterestBeyondPlan) "Independent common interest established.",
   instructionIf (g && !x.commonInterestBeyondPlan && x.provider.any properPlanProvider) "Pooled provider route.",
   instructionIf (eligible && x.failureByMember) "Employer failure alone preserves §401(a) or §408 plan status.",
   instructionIf (g && !eligible) "No statutory isolation of employer failure.",
   provider "Transfer attributable assets to separate successor, eligible plan or approved arrangement unless Treasury finds retention best.",
   provider "Assign attributable liability to failing employer alone subject to Treasury exception.",
   instructionIf (g && !x.commonInterestBeyondPlan && x.provider.any (·.secretarySetsAsideAfterDeficientPerformance)) "Treasury suspended protection following deficient administration.",
   instructionIf (admin && x.provider.any properPlanProvider) "Qualified provider.",
   pooled "Designate fiduciary, administrator and responsible tester.",
   pooled "Ensure Code and ERISA requirements.",
   pooled "Ensure required employer actions and information.",
   pooled "Register and disclose before operation.",
   pooled "Acknowledge roles in writing.",
   pooled "Ensure asset handlers and fiduciaries bonded under ERISA §412.",
   pooled "Treasury may audit or investigate.",
   pooled "Aggregate provider service persons under §414(b), (c), (m), (o).",
   pooled "Employer sponsors its attributed portion outside provider administration.",
   provider "Treasury implementation guidance required.",
   provider "Specify provider duties and employer actions.",
   provider "Specify termination and transfer procedures.",
   provider "Identify cases subject to asset and liability transfer terms.",
   provider "Consider persistent noncompliance.",
   provider "Protect good-faith reasonable pre-guidance compliance.",
   provider "Treasury publishes model pooled plan terms."]

def newSharedPlan (hasProvider : Bool) : EmployerPool :=
  let p : PooledAdministrator := ⟨true,true,true,true,false⟩
  ⟨false,false,false,true,2021,false,true,500000,510000,true,false,
    if hasProvider then some p else none,true,true,true⟩

theorem sufficient_contributions_pool_only_funding :
    !separatePoolFunding (newSharedPlan true) ∧ separatePoolDeduction (newSharedPlan true) ∧
    isolatePlanFailure (newSharedPlan true) ∧ !isolatePlanFailure (newSharedPlan false) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
