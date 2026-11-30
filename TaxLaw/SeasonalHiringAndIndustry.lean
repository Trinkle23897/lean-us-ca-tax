import TaxLaw.BusinessRecruitmentAwards

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

inductive JobSite where
  | outside | designatedTract | formerEnterpriseZone | militaryRecovery
  deriving DecidableEq, Repr, FromJson, ToJson

structure CreditEmployee where
  dates : HiringDate
  assignment : JobSite
  suspendedDesignation : Bool
  separatedAndRehired : Bool
  startRateCents : Nat
  minimumAtHire : Nat
  salary515 : Bool
  meanWeeklyMinutes : Nat
  targetedEmploymentResident : Bool
  withholding : Bool
  payroll : NewHire
  deriving Repr, ToJson, FromJson

structure NewEmploymentClaim where
  year : Nat
  confirmedIndustryCode : Nat
  pilotAtHire : Bool
  pilotThisYear : Bool
  priorNetReceiptsHere : Nat
  combinedOtherReceipts : Nat
  adultEnterprise : Bool
  relocatedWithinTwelveMonths : Bool
  offeredAllComparably : Bool
  timelyOriginal : Bool
  startYear : Nat
  firstHireYear : Nat
  acquiredBusiness : Bool
  baseAllRelatedAndAcquired : FT
  currentAllRelatedAndAcquired : FT
  groupWageShareBP : Nat
  trustIncomeShareBP : Option Nat
  workers : List CreditEmployee
  exits : List Separation
  applicableMinimumCents : Nat
  taxCapacity : Nat
  deriving Repr, ToJson, FromJson

def stateSectorProof (code : Nat) (p : IndustryProof) :=
  let valid := match p with
    | .ordinary => true
    | .semiconductor _ => code == 3344 || code/100 == 3344
    | .electricAircraft _ => code == 3364 || code/100 == 3364
    | .lithium _ => code == 212390 || code == 325180
    | .battery .. => code == 335910
  if valid then p else .ordinary

def necBusinessExclusion (x : NewEmploymentClaim) : Nat :=
  let k := x.confirmedIndustryCode
  if x.adultEnterprise then 5
  else if k == 561320 then 1
  else if [44,45].contains (k/10000) then 2
  else if [711110,722511,722513,722514,722515].contains k then 3
  else if [713210,721120,722410].contains k then 4 else 0

def jobReceipts (corp : Bool) (x : NewEmploymentClaim) :=
  x.priorNetReceiptsHere + if corp then x.combinedOtherReceipts else 0

def qualifiedPilotPeriod (year : Nat) (approved : Bool) := approved && 2014 ≤ year && year ≤ 2020

def certifyWorkerDates (x : NewEmploymentClaim) (w : CreditEmployee) : HiringDate :=
  {w.dates with industry := stateSectorProof x.confirmedIndustryCode w.dates.industry}

def startingFloorCA (x : NewEmploymentClaim) (w : CreditEmployee) : Nat :=
  let d := certifyWorkerDates x w
  if industrialPeriod {d with employeeYear := d.newHire.year} then w.minimumAtHire
  else if qualifiedPilotPeriod d.newHire.year x.pilotAtHire then 1000
  else (3*w.minimumAtHire+1)/2

def countForJobs (corp : Bool) (x : NewEmploymentClaim) (w : CreditEmployee) : Bool :=
  let d := certifyWorkerDates x w
  let special := industrialPeriod d
  let excluded := necBusinessExclusion x
  let sector := if excluded == 5 then Sector.alwaysExcluded else if excluded > 0 then .restricted
                else if special then .industrial else .ordinary
  let moved := x.relocatedWithinTwelveMonths && !x.offeredAllComparably
  x.timelyOriginal && allowableBusiness sector (jobReceipts corp x) moved &&
    (preflightNEC d).any (·.2.1) && (special || w.assignment != .outside) &&
    w.withholding && w.startRateCents ≥ startingFloorCA x w && (w.salary515 || 2100 ≤ w.meanWeeklyMinutes) &&
    qualifiesNEC special w.payroll

def claimableWageBand (x : NewEmploymentClaim) (w : CreditEmployee) : Nat :=
  let special := industrialPeriod (certifyWorkerDates x w)
  let floor := if special then x.applicableMinimumCents
    else if qualifiedPilotPeriod x.year x.pilotThisYear then 1000 else x.applicableMinimumCents*3/2
  if x.year == 2025 then newCents special w.payroll
  else (w.payroll.periods.map fun entry =>
    (min (7*x.applicableMinimumCents/2) entry.payRateCents - floor) *
      (if special then entry.hours else entry.hoursInside)).sum

def employmentBaseUnits (x : NewEmploymentClaim) : Nat :=
  if x.startYear == x.year then 0 else unitsFT x.baseAllRelatedAndAcquired

def annualHiringCredit (corp : Bool) (x : NewEmploymentClaim) : Option Increased := do
  guard (x.startYear ≤ x.firstHireYear && x.firstHireYear ≤ x.year && 2014 ≤ x.firstHireYear &&
    0 < x.applicableMinimumCents && (x.year != 2025 || x.applicableMinimumCents == 1650) &&
    (!corp || x.trustIncomeShareBP.isNone) && x.groupWageShareBP ≤ 10000 &&
    x.trustIncomeShareBP.all (· ≤ 10000) &&
    x.workers.all fun w => hiringDates w.dates && w.dates.employeeYear == x.year &&
      x.firstHireYear ≤ w.dates.newHire.year && w.minimumAtHire > 0 &&
      w.payroll.periods.all (fun q => q.hoursInside ≤ q.hours))
  let selected := x.workers.filter (countForJobs corp x)
  let count := selected.length
  let growth := DRD.ratio 10000 26000 (unitsFT x.currentAllRelatedAndAcquired - employmentBaseUnits x)
  let p := percentage growth count
  let wageCents := (selected.map (claimableWageBand x)).sum
  let before := DRD.ratio 35 10000 wageCents
  let group := DRD.ratio p 10000 before
  let taxpayer := DRD.ratio (x.groupWageShareBP*(x.trustIncomeShareBP.getD 10000)) 100000000 group
  return ⟨count,growth,p,before,grant taxpayer (some 5)⟩

def lithiumHiringYear (share : Nat) : NewEmploymentClaim :=
  let a : NewHire := ⟨.veteranLastTwelve,true,true,true,[⟨2650,2000,0⟩]⟩
  let h : CreditEmployee := ⟨necDate share,.outside,false,false,1700,1550,false,2400,false,true,a⟩
  ⟨2025,335910,false,false,2500000,0,false,false,false,true,2019,2023,false,
    ⟨1,[],[]⟩,⟨1,[2000],[]⟩,10000,none,[h],[],1650,5000⟩
end TaxLaw.CorporateEarningsLaw
