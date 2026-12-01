import TaxLaw.ReviewProcedureCommon
import TaxLaw.HealthAccountLevies
import TaxLaw.HealthAccounts
import TaxLaw.PlanEntry

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw
open EmployeePlan (Participant comparableGroup)

-- Only the cited January 1993 NAIC provisions, plus their necessary
-- implementing provisions, enter §4980C(c)(1).
def modelReference : ContractFault → Option String
  | .applications => some "NAIC Regulation §13"
  | .reporting => some "NAIC Regulation §14 + annual denials by class"
  | .marketingFiling => some "NAIC Regulation §20"
  | .salesStandards => some "NAIC Regulation §21 except C(1), C(6), and the accident/sickness inquiry"
  | .recommendation => some "NAIC Regulation §22"
  | .outlineFormat => some "NAIC Regulation §24"
  | .shoppersGuide => some "NAIC Regulation §25"
  | .rightToReturn => some "NAIC Act §6F, including application denials"
  | .outline => some "NAIC Act §6G"
  | .certificates => some "NAIC Act §6H"
  | .summary => some "NAIC Act §6I"
  | .monthlyReport => some "NAIC Act §6J"
  | .incontestability => some "NAIC Act §7"
  | _ => none

structure CareAudit where
  observations : LongCareFaults
  -- The Secretary determines satisfaction of incorporated model terms.
  -- Direct statutory duties and stricter-state compliance are separate.
  secretaryFoundModelViolation : List (DutyOmission × Bool)
  deriving Repr, ToJson, FromJson

def careStatus (x : CareAudit) (d : DutyOmission) : Option Bool :=
  if !d.qualifiedContract || d.satisfiedStricterStateRule then some false
  else if (modelReference d.missing).isNone then some (contractFaultRow d.missing).2
  else
    let facts := x.secretaryFoundModelViolation.filter fun (r,_) => r.key == d.key && r.missing == d.missing
    match (facts.map Prod.snd).eraseDups with
    | [yes] => some yes
    | _ => none

def careAssessment (x : CareAudit) : Nat × Nat :=
  let observations := x.observations.missing
  let certain := observations.filter (fun d => careStatus x d == some true)
  let possible := observations.filter (fun d => careStatus x d != some false)
  (longCareCharge {x.observations with missing := certain},longCareCharge {x.observations with missing := possible})

def careTerms (x : CareAudit) : Findings :=
  let (lower,upper) := careAssessment x
  let provisions := (x.observations.missing.filterMap (fun d => modelReference d.missing)).eraseDups
  [showIf true (.reference "26 USC 7702B(g)(2)(B), NAIC Long-Term Care Insurance Model Act and Regulation as of January 1993"),
   showIf (lower == upper) (.cents (100*lower : Nat)),
   showIf (lower != upper) (.units "established liability in dollars" lower),
   showIf (lower != upper) (.units "maximum liability on unresolved model terms in dollars" upper),
   showIf (lower != upper) (.missing "Secretary's finding under the incorporated 1993 model provision")] ++
    provisions.map (fun citation => showIf true (.reference citation))

def careRule : ReviewEvidence.Rule := ReviewEvidence.rule careTerms ⟨failedDenial,[]⟩

theorem contract_insured_day_and_state_exception :
    let outline : DutyOmission := ⟨(1,2,100),.outline,true,false⟩
    let pending := {failedDenial with missing := outline::failedDenial.missing.take 3}
    careAssessment ⟨failedDenial,[]⟩ = (100,100) ∧
    careAssessment ⟨pending,[]⟩ = (100,200) ∧
    careAssessment ⟨pending,[(outline,true)]⟩ = (200,200) := by decide +kernel

/-- Whole-year averages rounded up to the next employee for comparison
    to the integer limits. Include §414 group members and predecessors. -/
structure ArcherEmployer where
  priorFullYear : Option Nat
  secondPriorFullYear : Option Nat
  expectedIfNew : Nat
  eligibleContributionsInPriorSmallYearAfter1996 : Bool
  largestAverageAfter1996Before2025 : Nat
  employerMade106bContributionBy2007 : Bool
  eligibleIn2007 : Nat
  madeDeductible100ContributionIn2007 : Nat
  deriving Repr, ToJson, FromJson

def ArcherEmployer.small (p : ArcherEmployer) :=
  (match p.priorFullYear with
    | none => decide (p.expectedIfNew ≤ 50)
    | some n => n ≤ 50 || p.secondPriorFullYear.any (· ≤ 50)) ||
  (p.eligibleContributionsInPriorSmallYearAfter1996 && p.largestAverageAfter1996Before2025 ≤ 200)

def ArcherEmployer.participating (p : ArcherEmployer) :=
  p.small && (p.employerMade106bContributionBy2007 || (p.eligibleIn2007 > 0 &&
    5*p.madeDeductible100ContributionIn2007 ≥ p.eligibleIn2007))

structure CoverageClass where
  worker : Nat
  -- First-day status for a continuous period with fixed terms.
  firstMonth : Nat
  lastMonth : Nat
  coverage : Medical.Month
  extraFamilyMembers : Nat
  employerPlan : Bool
  usualWeeklyHours : Nat
  priorPay : Nat
  ownershipBP : Nat
  topPaid : Bool
  archerSelected : Bool
  activeMSAPre2008OrBeganWithParticipatingEmployer : Bool
  protectedContinuingMSAEmployee : Bool
  claimableDependent : Bool
  formerEmployee : Bool
  formerEmployerCOBRA : Bool
  bonaFideBargainingForHealth : Bool
  -- Employer money outside a cafeteria plan. Exclude rollovers,
  -- after-tax employee money, and separately tested cafeteria benefits.
  employerAmount : Nat
  deriving Repr, ToJson, FromJson

structure AccountClasses where
  archer : ArcherEmployer
  rows : List CoverageClass
  topPaidElection : Bool
  splitHSAFamilyTiers : Bool
  grantedWaiverCents : Nat
  deriving Repr, ToJson, FromJson

def comparableRow (hsa : Bool) (x : AccountClasses) (p : CoverageClass) :=
  let broad := x.rows.any (fun r => !r.archerSelected && !r.employerPlan && r.employerAmount > 0 &&
    r.formerEmployee == p.formerEmployee)
  let msa := p.employerPlan && (x.archer.small || p.protectedContinuingMSAEmployee) &&
    (p.activeMSAPre2008OrBeganWithParticipatingEmployer || x.archer.participating)
  let savings := (p.employerPlan || broad) && !p.claimableDependent &&
    !p.formerEmployerCOBRA && !p.bonaFideBargainingForHealth
  p.archerSelected != hsa && Medical.hdhp (!hsa) p.coverage && (if hsa then savings else msa)

def CoverageClass.asPerson (p : CoverageClass) (top : Bool) : Participant :=
  ⟨p.coverage.coverage == .family,p.usualWeeklyHours,EmployeePlan.highPay p.ownershipBP p.priorPay top p.topPaid,
   p.lastMonth+1-p.firstMonth,p.coverage.deductible,p.employerAmount⟩

def CoverageClass.tier (p : CoverageClass) (split : Bool) :=
  if p.coverage.coverage != .family then 0 else if split then min 3 p.extraFamilyMembers else 1

def CoverageClass.categoryId (p : CoverageClass) (hsa : Bool) :=
  if hsa && p.formerEmployee then 2 else if p.usualWeeklyHours < 30 then 1 else 0

def comparableMonth (hsa : Bool) (x : AccountClasses) (month : Nat) :=
  let rows := x.rows.filter (fun p => p.firstMonth ≤ month && month ≤ p.lastMonth && comparableRow hsa x p)
  let split := hsa && x.splitHSAFamilyTiers
  rows.all (fun a =>
    let peer := rows.filter (fun b => a.categoryId hsa == b.categoryId hsa)
    let same := peer.filter (fun b => a.tier split == b.tier split)
    comparableGroup hsa (same.map (·.asPerson x.topPaidElection)) &&
    peer.all (fun b =>
      let p := a.asPerson x.topPaidElection
      let q := b.asPerson x.topPaidElection
      a.tier split == 0 || b.tier split ≤ a.tier split ||
      (q.highlyPaid && !p.highlyPaid) || q.contribution*p.monthsEligible ≥ p.contribution*q.monthsEligible))

def accountsBill (hsa : Bool) (x : AccountClasses) : Option (Bool × Nat) := do
  guard (x.archer.madeDeductible100ContributionIn2007 ≤ x.archer.eligibleIn2007)
  guard (x.rows.all (fun p =>
    1 ≤ p.firstMonth && p.firstMonth ≤ p.lastMonth && p.lastMonth ≤ 12 && p.ownershipBP ≤ 10000 &&
    (!x.splitHSAFamilyTiers || p.coverage.coverage != .family || p.extraFamilyMembers > 0) &&
    (x.rows.filter (fun q => q.worker == p.worker && q.lastMonth ≥ p.firstMonth && q.firstMonth ≤ p.lastMonth)).length == 1))
  let same := x.rows.filter (fun p => p.archerSelected != hsa)
  let both := same.any (fun p => p.employerAmount > 0 && x.rows.any (fun q =>
    p.worker == q.worker && q.archerSelected == hsa && q.employerAmount > 0))
  guard (!both)
  let matched := (List.range 12).all (fun i => comparableMonth hsa x (i+1))
  let gross := if matched then 0 else 35*(same.map (·.employerAmount)).sum
  guard (x.grantedWaiverCents ≤ gross)
  return (matched,gross-x.grantedWaiverCents)

def accountClassTerms (hsa : Bool) (x : AccountClasses) : Findings :=
  [showIf true (.barred "Employer payments to both the Archer MSA and HSA of the same employee"),
   showIf (!hsa) (.finding "Small employer under §220(c)(4)" x.archer.small)] ++
  match accountsBill hsa x with
  | none => [showIf true (.missing "Reconcile coverage months, one funded account type per worker, family tiers and actual waiver")]
  | some (ok,tax) =>
    [showIf true (.finding "Comparable employer contributions for this account type" ok),
     showIf true (.cents tax)]

def pairedClasses (hsa : Bool) (hours : Nat) : AccountClasses :=
  let p : CoverageClass := ⟨1,1,12,⟨.individual,3000,5000,true,false⟩,0,true,40,155001,0,true,
    !hsa,true,false,false,false,false,false,1000⟩
  ⟨⟨some 50,some 52,0,false,52,true,0,0⟩,
   [p,{p with worker := 2, usualWeeklyHours := hours, priorPay := 90000, employerAmount := 1200}],false,true,0⟩
def accountClassRule (hsa : Bool) := ReviewEvidence.rule (accountClassTerms hsa) (pairedClasses hsa 30)

theorem archer_has_no_high_pay_exception :
    accountsBill true (pairedClasses true 30) = some (true,0) ∧
    accountsBill false (pairedClasses false 30) = some (false,77000) ∧
    accountsBill false (pairedClasses false 29) = some (true,0) ∧
    !({(pairedClasses false 30).archer with priorFullYear := some 51}).small := by decide +kernel

inductive HoursMethod where
  | actual | daily | weekly
  deriving Repr, DecidableEq, ToJson, FromJson

inductive HoursPeriod where
  | calendarMonth | fourWeekMonth | fiveWeekMonth
  | standardLookBack (months stabilityMonths administrativeDays : Nat)
  deriving Repr, ToJson, FromJson

structure ServiceRecord where
  method : HoursMethod
  period : HoursPeriod
  measuringPriorYearForEmployerSize : Bool
  hourlyWorker : Bool
  -- Paid work and paid time off after regulatory exclusions.
  actualHours : Option Nat
  creditedDays : Nat
  creditedWeeks : Nat
  understatesHoursForSubstantialNumberOfWorkers : Bool
  deriving Repr, ToJson, FromJson

def serviceHours (x : ServiceRecord) : Option (Nat × Bool) := do
  let target ← match x.period with
    | .calendarMonth => some 130
    | .fourWeekMonth => if x.measuringPriorYearForEmployerSize then none else some 120
    | .fiveWeekMonth => if x.measuringPriorYearForEmployerSize then none else some 150
    | .standardLookBack months _ admin =>
      if x.measuringPriorYearForEmployerSize || months < 3 || months > 12 || admin > 90 then none
      else some (130*months)
  let hours ← match x.method with
    | .actual => x.actualHours
    | .daily => some (8*x.creditedDays)
    | .weekly => some (40*x.creditedWeeks)
  guard (x.method == .actual || (!x.hourlyWorker && !x.understatesHoursForSubstantialNumberOfWorkers &&
    !(hours < target && x.actualHours.any (· ≥ target))))
  let full := decide (hours ≥ target)
  if let .standardLookBack months stability _ := x.period then
    guard (if full then stability ≥ 6 && stability ≥ months else stability > 0 && stability ≤ months)
  return (hours,full)

def hoursTerms (x : ServiceRecord) : Findings :=
  match serviceHours x with
  | none => [showIf true (.missing "Use actual paid hours or a permissible nonhourly equivalency and measurement/stability period")]
  | some (n,full) =>
    [showIf true (.units "credited hours of service" n),
     showIf true (.finding "Full-time for the selected month or stability period" full),
     showIf (x.measuringPriorYearForEmployerSize && !full) (.ratio (min n 120 : Nat) 120)]

def oneMonth : ServiceRecord := ⟨.actual,.calendarMonth,true,true,some 120,15,4,false⟩
def hoursRule : ReviewEvidence.Rule := ReviewEvidence.rule hoursTerms oneMonth

theorem equivalent_and_monthly_full_time_differ :
    serviceHours oneMonth = some (120,false) ∧
    serviceHours {oneMonth with actualHours := some 130} = some (130,true) ∧
    serviceHours {oneMonth with actualHours := some 130, method := .daily, hourlyWorker := false} = none ∧
    serviceHours {oneMonth with measuringPriorYearForEmployerSize := false, period := .fourWeekMonth} = some (120,true) :=
  by decide +kernel

end TaxLaw.ReviewProcedure
