import TaxLaw.CertificationOfStateEmployees

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

def administrationOfNEC (corp : Bool) (x : NewEmploymentClaim) : List Finding :=
  let c := annualHiringCredit corp x
  let ok := c.isSome
  let check := instructionIf true
  let w := workerCount x
  let d := fun (z : CreditEmployee) => certifyWorkerDates x z
  let timely := fun (z : CreditEmployee) => (d z).requested.stamp ≤ employeeDeadline (d z)
  let specialWindow := fun (z : CreditEmployee) => (d z).newHire.year == 2023 && specialIndustry (d z).industry
  let missing := fun (z : CreditEmployee) => (preflightNEC (d z)).any (·.2.2)
  let start := x.startYear == x.year
  let aggregated := check "Single employer for §267, §318 or §707 related businesses."
  let successor := instructionIf x.acquiredBusiness "Continuity on major business or unit acquisition with continued employment."
  [ratioIf ok ((c.map (·.netFTE10000)).getD 0) 10000,
   check "Measure net increase by annual California FTEs.",
   ratioIf ok (employmentBaseUnits x) 26000,
   ratioIf ok (unitsFT x.currentAllRelatedAndAcquired) 26000,
   countIf start 0,
   check "Apply group and business-start tests.",
   aggregated,
   instructionIf start (if corp then "Apply §24416(g) except paragraph (7)." else "Apply §17276(g) except paragraph (7)."),
   w (fun z => !specialWindow z && timely z) ++ check "Request within 30 days of UI §1088.5 report.",
   w (fun z => specialWindow z && timely z) ++ check "2023 special window ends January 31, 2024.",
   check "Provide identifying data, hire date, pay, prior receipts and targeted area status.",
   w (fun z => z.dates.newHire.year < x.year && onTimeNEC (d z)) ++ check "Certify prior hires by day 15 of month 3.",
   w (fun z => industrialPeriod (d z) && z.dates.providedVerificationOnRequest),
   check "FTB prescribes verification.",
   w missing ++ instructionIf (x.workers.any missing) "Assess as mathematical error under §19051.",
   check "Tentative reservation alone does not confer eligibility.",
   check "FTB administration required.",
   w (·.payroll.reservedOnTime),
   check "Determine annual aggregate and small-business reservations.",
   w (·.targetedEmploymentResident) ++ check "Expedite, without changing eligibility.",
   instructionIf (2014 ≤ x.year && x.year < 2026) "Publish searchable employer, credit and jobs data despite §19542.",
   countIf (x.year ≥ 2014) (2014+5*((x.year-2014)/5)) ++ check "Finance redesignates each fifth January 1.",
   check "Redesignation takes effect after one year.",
   check "Aggregate specified employers.",
   aggregated,
   check (if corp then "Controlled corporations form one employer." else "Commonly controlled unincorporated businesses form one employer."),
   ratioIf ok x.groupWageShareBP 10000] ++
  if corp then
    [successor,check "Use §1563(a).",check "More than 50% replaces at least 80% in §1563(a)(1).",
     check "Disregard §1563(a)(4) and (e)(3)(C).",check "Apply analogous §46(e) and (h) rules as of November 4, 1990.",
     check "Cover §593 organizations.",check "Cover taxable RICs and REITs."]
  else [check "Use analogous §23626(h) controlled-group principles.",successor]

def exitCauseNEC : Termination → Nat
  | .voluntary => 1 | .disability .. => 2 | .misconduct => 3 | .substantialReduction => 4
  | .replaced .. => 5 | .seasonalRehire => 6 | .changedForm .. => 7 | .other => 0

def endsOfEmployment (corp : Bool) (x : NewEmploymentClaim) : List Finding :=
  let exempts := fun n => countIf true (x.exits.filter fun p =>
    p.serviceMonthsCompleted < 36 && exitCauseNEC p.event == n && jobException p.event).length
  let tax := (x.exits.map additionalTax).sum
  let check := instructionIf true
  let trust := x.trustIncomeShareBP
  let w := workerCount x
  let credit := annualHiringCredit corp x
  List.flatten [
    [amountIf true tax,check "Apply exception tests within first 36 service months.",
     exempts 1,exempts 2,exempts 3,exempts 4,exempts 5,exempts 6,exempts 7,
     instructionIf (tax > 0) "Do not include the added tax in credit capacity."],
    if corp then [] else [instructionIf trust.isSome "Estate or trust apportionment.",
      ratioIf trust.isSome (trust.getD 0) 10000,instructionIf trust.isSome "Beneficiary treated as employer."],
    [awardUse (credit.map fun c => post c.credit x.taxCapacity 0) (some 5),
     check "FTB guidance outside APA.",check "Finance projects claims from FY 2013–14 through 2020–21.",
     check "Report by March 1 each year to budget committee and identify options where claims trail forecasts.",
     dateIf true ⟨2025,3,1⟩ ++ check "Include specified industry claims.",
     dateIf true ⟨2029,12,1⟩,
     w (fun z => 2026 ≤ x.year && countForJobs corp x z && z.dates.performedInDesignatedAreaOnHire),
     w (fun z => countForJobs corp x z && z.suspendedDesignation) ++ check "Retain designation for the remaining original sixty months."],
    if corp then [] else [check "§41 findings for expansion.",
      check "Promote investment in California semiconductor, lithium and electric airplane operations.",
      check "Measure total credit claimed in covered industries."],
    [dateIf true ⟨2023,1,1⟩]
  ]

def growthReservationRows (corp : Bool) (x : NewEmploymentClaim) : List Finding :=
  List.flatten [employmentTestsCA corp x,stateWageScreen corp x,administrationOfNEC corp x,endsOfEmployment corp x]

def lithiumAfterExpansion : NewEmploymentClaim :=
  let y := lithiumHiringYear 450000
  let next := y.workers.map fun w => {w with
    dates := {w.dates with employeeYear := 2026, annualStatement := some ⟨2026,3,10⟩}}
  {y with year := 2026, workers := next, applicableMinimumCents := 1690}

theorem half_receipts_and_end_of_waiver :
    (annualHiringCredit false (lithiumHiringYear 449999)).map (·.credit.earned) = some 0 ∧
    (annualHiringCredit true (lithiumHiringYear 450000)).map (·.credit.earned) = some 7000 ∧
    (annualHiringCredit true lithiumAfterExpansion).map (·.credit.earned) = some 0 := by decide +kernel

theorem separate_nec_recapture_tax :
    terminationTax ⟨.other,35,7000⟩ = (7000,0) ∧
    terminationTax ⟨.other,36,7000⟩ = (0,0) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
