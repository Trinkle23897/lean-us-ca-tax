import TaxLaw.BenefitsCredits

namespace TaxLaw.EmployerCredit
open SourceReading Lean
open California (Date)

def termCredit (last : Nat) {α : Type} (f : α → Nat) :=
  direct (fun x : Nat × α => x.1 ≤ last) (fun x => f x.2)

def jointEmployment : Article "US:45A" :=
  ⟨termCredit 2021 (fun q : List Nat × List Nat =>
    DRD.ratio 1 5 ((q.1.map (min 20000)).sum-(q.2.map (min 20000)).sum))⟩
def mineEmployment : Article "US:45N" :=
  ⟨termCredit 2021 (fun q : List Nat =>
    (q.map (fun n => min 10000 (DRD.ratio 1 5 n))).sum)⟩
def farmProtection : Article "US:45O" :=
  ⟨termCredit 2012 (fun q : List (Nat × Nat) =>
    min 2000000 (q.map (fun n => min (100000-n.2) (DRD.ratio 3 10 n.1))).sum)⟩

inductive Tips where
  | serving | beauty | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure Month where
  kind : Tips
  customaryDeemedAndTaxed : Bool
  hours : Nat
  directWageCents : Nat
  tipsCents : Nat
  creditableOnlyMedicareCents : Nat
  deriving Repr, ToJson, FromJson

def creditableTips (s : Month) :=
  let base := if s.kind == .serving then 515 else 725
  if s.kind != .other && s.customaryDeemedAndTaxed then s.tipsCents - (s.hours*base-s.directWageCents) else 0
def weightedFICA (m : Month) :=
  145*creditableTips m + 620*(creditableTips m-m.creditableOnlyMedicareCents)
def paidTips (taxable : List Month) :=
  DRD.ratio 1 1000000 (taxable.map weightedFICA).sum
def tipsBusiness : Article "US:45B" :=
  ⟨direct (fun t : Bool × List Month => t.1 && t.2.all
      (fun m => m.creditableOnlyMedicareCents ≤ creditableTips m))
    (fun t => let n := paidTips t.2; (n,n,"credit and deduction reduction"))⟩

structure TrialBenefit where
  designationWindowAndAllConditions : Bool
  usPatients : Nat
  noReasonableRecovery : Bool
  here : Bool
  inadequateUSPopulation : Bool
  domesticOrUnrelatedProvider : Bool
  eligible : Nat
  externallyFunded : Nat
  reduced280C : Bool

def eligibleSavings (x : TrialBenefit) :=
  x.designationWindowAndAllConditions &&
    (x.usPatients < 200000 || (200000 < x.usPatients && x.noReasonableRecovery)) &&
    (x.here || (x.inadequateUSPopulation && x.domesticOrUnrelatedProvider))

def clinicalCredit : Article "US:45C" :=
  ⟨direct eligibleSavings (fun x =>
     let paid := x.eligible-x.externallyFunded
     (DRD.ratio (if x.reduced280C then 79 else 100) 400 paid,
       "not current section 41 expenses, include qualified portion in future base"))⟩

def childcare (year : Nat) (small : Bool) (facility reference : Nat) :=
  let cap := if year == 2025 then 150000 else if small then 600000 else 500000
  let rate := if year == 2025 then 25 else if small then 50 else 40
  min cap ((rate*facility + 10*reference + 50)/100)
def careRecapturePct (year : Nat) :=
  if year ≤ 3 then 100 else if year ≤ 9 then 100-15*(year-3) else if year == 10 then 10 else 0

structure Childcare where
  year : Nat
  smallBusiness : Bool
  eligibleFacilityCosts : Nat
  eligibleReferralCosts : Nat
  eventWithoutExceptionAtYear : Option Nat
  originalIncreaseUsed : Nat
def employerChildCare : Article "US:45F" :=
  ⟨direct (fun q : Childcare => q.year == 2025 || q.year == 2026)
    (fun q => (childcare q.year q.smallBusiness q.eligibleFacilityCosts q.eligibleReferralCosts,
     q.eventWithoutExceptionAtYear.map fun i => DRD.ratio (careRecapturePct i) 100 q.originalIncreaseUsed))⟩

theorem date_changes_rate :
    childcare 2025 true 800000 0 = 150000 ∧ childcare 2026 true 800000 0 = 400000 ∧
    childcare 2026 false 800000 0 = 320000 := by decide +kernel

def payrollSubstitute (days gross : Nat) :=
  if days < 91 then 0 else DRD.ratio 1 5 (min 20000 gross)
def militaryAbsence : Article "US:45P" :=
  ⟨direct (fun s : Option Nat × Nat × Nat × Nat => !s.1.any (fun y => y ≤ 2025 && 2025 ≤ y+2))
    (fun s => let n := payrollSubstitute s.2.1 s.2.2.1; (n,s.2.2.2-n))⟩

structure Leave where
  writtenTwoWeeksPartTimeProtection : Bool
  employedMonths : Nat
  compensation2024 : Nat
  replacedPctExcludingStateMandate : Nat
  qualifiedPaidFirstTwelveWeeks : Nat
  usualPayForLeave : Nat

def payLeave (p : Leave) :=
  let pct := min 100 p.replacedPctExcludingStateMandate
  DRD.ratio pct 400 (min p.qualifiedPaidFirstTwelveWeeks p.usualPayForLeave)
def protectedLeave : Article "US:45S" :=
  ⟨direct (fun x => x.writtenTwoWeeksPartTimeProtection && x.employedMonths ≥ 12 &&
      x.compensation2024 ≤ 93000 && x.replacedPctExcludingStateMandate ≥ 50) payLeave⟩

inductive HiringGroup where
  | certifiedOther | summerYouth | longFamily
  | qualifyingVeteran (eligibleRecentDisability disabled unemployedSix : Bool)
  deriving Repr, ToJson, FromJson, DecidableEq
def jobCap : HiringGroup → Nat
  | .certifiedOther => 6000
  | .summerYouth => 3000
  | .longFamily => 10000
  | .qualifyingVeteran recent disabled prolonged =>
    if prolonged then (if disabled then 24000 else 14000) else if recent then 12000 else 6000

structure WorkOpportunity where
  begins : Date
  certifiedClass : HiringGroup
  certifiedBeforeStart : Bool
  prescreenByOfferAndTimelySignedRequestWithin28 : Bool
  unrelatedNotRehiredAndCertified : Bool
  hours : Nat
  firstYearAvailableWages : Nat
  secondYearAvailableWages : Nat
  deriving Repr, ToJson, FromJson

def earnedJobs (e : WorkOpportunity) :=
  if !e.begins.valid || e.begins.stamp > 20251231 || !e.unrelatedNotRehiredAndCertified ||
      !(e.certifiedBeforeStart || e.prescreenByOfferAndTimelySignedRequestWithin28) || e.hours < 120 then 0
  else
    let rate := if e.hours < 400 then 25 else 40
    let first := min (jobCap e.certifiedClass) e.firstYearAvailableWages
    let second := if e.certifiedClass == .longFamily then min 10000 e.secondYearAvailableWages else 0
    (rate*first + 50*second+50)/100

def targetedGroup : Article "US:51" := ⟨direct (fun _ => true) earnedJobs⟩

structure Controlled where
  commonControlOrQualifiedOverHalfChain : Bool
  exemptOtherThanCoop521 : Bool
  allWages : Nat
  memberWages : Nat
  groupCredit : Nat
def groupShare : Article "US:52" :=
  ⟨direct (fun q : Controlled => q.commonControlOrQualifiedOverHalfChain &&
      0 < q.allWages && q.memberWages ≤ q.allWages)
    (fun q => if q.exemptOtherThanCoop521 then (0,true)
      else (DRD.ratio q.memberWages q.allWages q.groupCredit,false))⟩

theorem starts_too_late (e : WorkOpportunity) (h : 20251231 < e.begins.stamp) :
    earnedJobs e = 0 := by simp [earnedJobs,h]

structure Business where
  tippedEmployee : Month
  job : WorkOpportunity
  childcareCost : Nat
  previousWageUseAndEligibilityConfirmed : Bool
  deriving Repr, FromJson, ToJson
structure Benefits where
  tipsBaseCents : Nat
  ficaCredit : Nat
  hiringCredit : Nat
  care2025 : Nat
  deriving Repr, ToJson, DecidableEq

def employer (x : Business) : Except String Benefits := do
  let s := x.tippedEmployee
  if !x.previousWageUseAndEligibilityConfirmed || !x.job.begins.valid ||
      s.creditableOnlyMedicareCents > creditableTips s then
    throw "Require earned 2025 amounts, separate employees, no double credit, and eligible wages after grant and event limitations"
  return ⟨creditableTips s,paidTips [s],earnedJobs x.job,childcare 2025 false x.childcareCost 0⟩

def job (hours : Nat) (beauty := false) : Business :=
  ⟨⟨if beauty then .beauty else .serving,true,100,51500,120000,0⟩,
    ⟨⟨2025,8,1⟩,.qualifyingVeteran true true true,false,true,true,hours,24000,0⟩,800000,true⟩

theorem hours_differ :
    earnedJobs (job 119).job = 0 ∧ earnedJobs (job 120).job = 6000 ∧
    earnedJobs (job 399).job = 6000 ∧ earnedJobs (job 400).job = 9600 ∧
    creditableTips (job 400 true).tippedEmployee = 99000 := by decide +kernel

end TaxLaw.EmployerCredit
