import TaxLaw.SeasonalHiringAndIndustry

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

def workerCount (x : NewEmploymentClaim) (f : CreditEmployee → Bool) : Finding :=
  countIf true (x.workers.filter f).length

def workerClass (x : NewEmploymentClaim) (q : Nat) : Finding :=
  workerCount x fun w =>
    let cls := match w.payroll.target with
      | .unemployedSixMonths false => 1 | .veteranLastTwelve => 2 | .previousEarnedIncomeCredit => 3
      | .felony => 4 | .assistance => 5 | _ => 0
    q == cls

def employmentTestsCA (corp : Bool) (x : NewEmploymentClaim) : List Finding :=
  let credit := annualHiringCredit corp x
  let good := credit.isSome
  let k := x.confirmedIndustryCode
  let small := jobReceipts corp x < 2000000 && !x.adultEnterprise
  let w := workerCount x
  let industry := fun (z : CreditEmployee) => (certifyWorkerDates x z).industry
  let special := fun (z : CreditEmployee) => industrialPeriod (certifyWorkerDates x z)
  let code := fun (cond : IndustryProof → Bool) => w fun z => cond (industry z)
  let cls := workerClass x
  let exclusions := necBusinessExclusion x
  let forbid := fun n => instructionIf (!small && exclusions == n) "Excluded employer."
  let hours := x.currentAllRelatedAndAcquired
  let check := instructionIf good
  [stateCreditBasis corp ++ optionalAmount (credit.map (·.credit.earned)) ++ reviewIf (!good) "Check group totals, worker dates, payroll, minimum rate and ownership.",
   w special,
   optionalAmount (credit.map (·.credit.earned)),
   instructionIf (x.relocatedWithinTwelveMonths && !small) "For geographic relocation, offer comparable work in writing at the new site to every prior employee.",
   instructionIf x.relocatedWithinTwelveMonths "Gain of qualified employees inside, loss of full-time employees outside, within twelve months.",
   instructionIf small "No relocation condition.",
   amountIf (!x.timelyOriginal) 0,
   check "Use employee, business and wage definitions.",
   optionalAmount (credit.map (·.preliminary)),
   ratioIf good ((credit.map (·.applicableBP)).getD 0) 10000,
   ratioIf good 35 100,
   countIf good (x.firstHireYear-1),
   instructionIf x.acquiredBusiness "Include gift, inheritance, divorce and other transfers.",
   ratioIf good (unitsFT hours) 26000,
   ratioIf good (hours.hourly.map (min 2000)).sum 2000,
   ratioIf good (hours.salaried.map (min 52)).sum 52,
   w (·.assignment == .designatedTract) ++ check "Finance must find both top-quartile unemployment and poverty.",
   w (fun z => z.assignment == .formerEnterpriseZone || z.assignment == .militaryRecovery),
   w (·.assignment == .formerEnterpriseZone) ++ check "Specified 2011–2013 zones except disqualified lowest-quartile tracts.",
   w (·.assignment == .militaryRecovery),
   code (fun p => p matches .electricAircraft _),
   code (fun p => p matches .lithium _),
   code (fun p => p matches .battery ..),
   centsIf good x.applicableMinimumCents,
   w (countForJobs corp x),
   w (fun z => !special z && qualifiesNEC false z.payroll),
   w special,
   w (fun z => z.startRateCents ≥ startingFloorCA x z),
   w (fun z => z.dates.newHire.year ≥ 2014),
   w (·.dates.performedInDesignatedAreaOnHire),
   w (fun z => z.salary515 || 2100 ≤ z.meanWeeklyMinutes),
   w (fun z => 2100 ≤ z.meanWeeklyMinutes),
   w (·.salary515),
   w (fun z => qualifiedGroup z.payroll.target),
   cls 1,
   cls 2,
   cls 3,
   cls 4,
   cls 5,
   w (·.payroll.fullTimeFirstSixtyMonths),
   w (fun z => special z || z.assignment != .outside),
   w (fun z => z.assignment != .outside && z.dates.performedInDesignatedAreaOnHire),
   code (fun p => p matches .semiconductor true),
   code (fun p => p matches .electricAircraft true),
   code (fun p => p matches .lithium true),
   w (fun z => k == 335910 && special z),
   ratioIf (k == 335910) 1 2,
   check "Pass-through eligibility determined at entity level. Allocate to owners under applicable law.",
   countIf (!small && exclusions != 0) k,
   forbid 1,
   forbid 2,
   forbid 3,
   forbid 4,
   forbid 5,
   check "Apply statutory entertainment-business definitions.",
   instructionIf x.adultEnterprise "Adult entertainment enterprise.",
   instructionIf x.adultEnterprise "Apply prescribed visibility standard.",
   instructionIf small "Restricted sectors eligible under small-business exception."]

def stateWageScreen (corp : Bool) (x : NewEmploymentClaim) : List Finding :=
  let w := workerCount x
  let rate := x.applicableMinimumCents
  let pilot := qualifiedPilotPeriod x.year x.pilotThisYear
  let band := fun (special : Bool) =>
    let staff := x.workers.filter fun z => countForJobs corp x z && industrialPeriod (certifyWorkerDates x z) == special
    centsIf (!staff.isEmpty) (staff.map (claimableWageBand x)).sum
  let check := instructionIf true
  [w (·.withholding),
   centsIf (!pilot) (3*rate/2) ++ centsIf true (7*rate/2) ++ band false,
   centsIf pilot 1000,
   instructionIf pilot "Special pilot-site definition.",
   instructionIf pilot "GO-Biz designation.",
   instructionIf pilot "Require below-state-average wages, high poverty or high unemployment.",
   countIf pilot 5 ++ instructionIf pilot "Required high-poverty or unemployment area among designations.",
   dateIf true ⟨2020,12,31⟩ ++ instructionIf pilot "Four years plus discretionary extension up to three years.",
   instructionIf pilot "Apply statutory pilot designation procedure.",
   centsIf (2023 ≤ x.year && x.year ≤ 2025) rate ++ band true,
   w (·.separatedAndRehired) ++ check "Do not restart sixty-month clock for rehire.",
   w (fun z => z.suspendedDesignation && !z.dates.performedInDesignatedAreaOnHire),
   check "Seasonal employment follows regular, predictable annual demand.",
   countIf (x.confirmedIndustryCode == 3344 || x.confirmedIndustryCode/100 == 3344) x.confirmedIndustryCode,
   amountIf (!x.adultEnterprise && jobReceipts corp x < 2000000) (jobReceipts corp x),
   amountIf true x.priorNetReceiptsHere,
   check "Test receipts at partnership or S entity."] ++
  (if corp then [amountIf true (jobReceipts true x)] else []) ++
  [instructionIf x.adultEnterprise "No small-business status.",
   check "Apply adult-business definitions to small-business determination.",
   instructionIf x.adultEnterprise "Covered commercial establishment.",
   instructionIf x.adultEnterprise "Apply specified visibility standard.",
   workerClass x 1,
   check "Unemployed period requires absence of §13020 wages.",
   check "No §401(c)(1)(B) self-employment.",
   check "No registered full-time enrollment."]
end TaxLaw.CorporateEarningsLaw
