import TaxLaw.CleanProperty

namespace TaxLaw.EmployerCredit
open Lean SourceReading

/-- Form 8881. Contributions, credit years and coverage eligibility
    are separately established in each of its three parts. -/
structure Participant where
  wages3121 : Nat
  qualifyingNonElective : Nat
  militarySpouseNotHighlyCompensatedInFirstThreeYears : Bool
  immediateContributionsVestedAndEligibleWithinTwoMonths : Bool
  deriving Repr, FromJson, ToJson

def spouseCredit (e : Participant) :=
  if e.militarySpouseNotHighlyCompensatedInFirstThreeYears &&
      e.immediateContributionsVestedAndEligibleWithinTwoMonths then
    200 + min 300 e.qualifyingNonElective else 0
def firstYears (year limit : Nat) := 0 < year && year ≤ limit
def pensionRate (year : Nat) :=
  if firstYears year 5 then 100-25*(year-2) else 0
def contributionCents (year : Nat) (e : Participant) :=
  if e.wages3121 ≤ 105000 then min 100000 (e.qualifyingNonElective*pensionRate year) else 0

structure Retirement where
  startupYear : Nat
  startQualifyingCount : Nat
  eligibleNHCE : Nat
  startupPaid : Nat
  priorPlanBarsStartupOrContributions : Bool
  contributionYear : Nat
  employeeCount6a : Nat
  autoEnrollmentYear : Nat
  arrangementMaintained : Bool
  eligibleAutoEmployer : Bool
  eligibleMilitaryEmployer : Bool
  contributions : List Participant
  plansGroupContributionsTimingAndElectionsConfirmed : Bool
  deriving Repr, FromJson, ToJson

def prior (n : Nat) := 100-2*(n-50)
def startup (r : Retirement) :=
  if r.startQualifyingCount > 100 || r.priorPlanBarsStartupOrContributions ||
      r.eligibleNHCE == 0 || !firstYears r.startupYear 3 then 0
  else
    let limit := max 500 (min 5000 (250*r.eligibleNHCE))
    min limit (if r.startQualifyingCount ≤ 50 then r.startupPaid else DRD.ratio 1 2 r.startupPaid)

def contributions (q : Retirement) :=
  if q.priorPlanBarsStartupOrContributions then 0 else
    DRD.ratio (prior q.employeeCount6a) 10000
      (q.contributions.map (contributionCents q.contributionYear)).sum
def automatic (x : Retirement) :=
  if x.eligibleAutoEmployer && firstYears x.autoEnrollmentYear 3 && x.arrangementMaintained then 500 else 0
def service (x : Retirement) :=
  if x.eligibleMilitaryEmployer then (x.contributions.map spouseCredit).sum else 0

def startSaving : Article "US:45E" :=
  ⟨direct Retirement.plansGroupContributionsTimingAndElectionsConfirmed
     (fun s => startup s + contributions s)⟩
def enroll : Article "US:45T" :=
  ⟨direct Retirement.plansGroupContributionsTimingAndElectionsConfirmed automatic⟩
def uniformedSpouse : Article "US:45AA" :=
  ⟨direct Retirement.plansGroupContributionsTimingAndElectionsConfirmed service⟩

theorem above_wage (p : Participant) (year : Nat) (high : 105000 < p.wages3121) :
    contributionCents year p = 0 ∧ spouseCredit p ≤ 500 := by
  unfold contributionCents spouseCredit
  split <;> split <;> omega

structure SavingsCredit where
  startupExpenses : Nat
  nonElective : Nat
  automaticArrangement : Nat
  military : Nat
  totalBefore38 : Nat
  deriving DecidableEq, Repr, ToJson

def pension (q : Retirement) : Except String SavingsCredit := do
  if !q.plansGroupContributionsTimingAndElectionsConfirmed then
    throw "Confirm group size, prior plans, non-elective DC contributions and military spouses. Use 2025 Form 8881"
  let a := startup q
  let b := contributions q
  let c := automatic q
  let d := service q
  return ⟨a,b,c,d,a+b+c+d⟩

def startupCase (headcount pay : Nat) : Retirement :=
  ⟨1,headcount,12,3600,false,1,headcount,1,true,headcount ≤ 100,headcount ≤ 100,
   [⟨pay,1600,false,false⟩,⟨36000,300,true,true⟩],true⟩

structure Clinic where
  eligibleTwoYearsSHOPOrExceptionAndHalfPremium : Bool
  hoursOfIncludedPersons : List Nat
  totalCompensation : Nat
  premiumsPaid : Nat
  sameAtAveragePremium : Nat
  stateSubsidiesAndAvailableCredits : Nat
  taxExempt : Bool
  exemptPayrollTaxCeiling : Nat
  allGroupsAndSeasonalRulesConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure SHOPResult where
  fte : Nat
  averageRounded : Nat
  initial : Nat
  sizeReduction : Nat
  wageReduction : Nat
  unreimbursed : Nat
  allowable : Nat
  deriving DecidableEq, Repr, ToJson

def shop (s : Clinic) :=
  let hours := (s.hoursOfIncludedPersons.map (min 2080)).sum
  let fte := max 1 (hours/2080)
  let w := (s.totalCompensation/(1000*fte))*1000
  let ok := s.eligibleTwoYearsSHOPOrExceptionAndHalfPremium && 0 < hours && fte < 25 && w < 67000
  let n := if ok then DRD.ratio (if s.taxExempt then 35 else 50) 100 (min s.premiumsPaid s.sameAtAveragePremium) else 0
  let size := DRD.ratio (fte-10) 15 n
  let wage := DRD.ratio (w-33300) 33300 n
  let outOfPocket := s.premiumsPaid-s.stateSubsidiesAndAvailableCredits
  let total := min (n-size-wage) outOfPocket
  SHOPResult.mk fte w n size wage outOfPocket
    (if s.taxExempt then min s.exemptPayrollTaxCeiling total else total)

def groupHealth : Article "US:45R" := ⟨direct Clinic.allGroupsAndSeasonalRulesConfirmed shop⟩

theorem unreimbursed_ceiling (p : Clinic) :
    (shop p).allowable + min p.premiumsPaid p.stateSubsidiesAndAvailableCredits ≤ p.premiumsPaid := by
  dsimp [shop]; split <;> omega

def shop2025 (q : Clinic) : Except String SHOPResult := do
  if !q.allGroupsAndSeasonalRulesConfirmed then throw "Review subsidy, wages, included employees, hours, SHOP, plan and regional cap"
  return shop q

def clinic (annualWage : Nat) (subsidy := 0) : Clinic :=
  ⟨true,List.replicate 16 2080,16*annualWage,50000,48000,subsidy,false,0,true⟩

end TaxLaw.EmployerCredit
