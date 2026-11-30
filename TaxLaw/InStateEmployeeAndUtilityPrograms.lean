import TaxLaw.CaliforniaLinkedCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

def transmissionCostRows (corporate : Bool) (x : Lines) : List Finding :=
  let year := x.yearBeginning ≥ 2026 && x.yearBeginning < 2036
  let z := lineCredit x
  let p := x.projects.filter eligibleProject
  let w := (p.flatMap (·.directOwnCostsPaidThisYear)).filter (·.1 == .withheldWage)
  [stateCreditBasis corporate ++ amountIf true z.proposed,
   instructionIf year "Use the eligible project definitions.",
   instructionIf year "Administering institution is the California Infrastructure and Economic Development Bank.",
   countIf year p.length,amountIf year (p.map ownCost).sum,
   instructionIf (year && x.participatingParty) "Eligible participating party.",
   amountIf year (w.map Prod.snd).sum,awardUse (some z.current) (some 8),
   amountIf (year && x.claims) z.noDeductionOrEquityReturnOnPortion,
   instructionIf (z.noDeductionOrEquityReturnOnPortion > 0) "No return on equity for the claimed project portion.",
   countIf year (z.bankReportsAndSuppliesDetails.filter id).length ++
     instructionIf year "Bank notifies FTB of approved project assistance and supplies requested data.",
   instructionIf z.ftbMayRegulate "FTB may regulate implementation.",
   instructionIf (!z.subjectTo41) "RTC §41 inapplicable.",dateIf true ⟨2036,12,1⟩]

def approvedEquityLicense (corporate : Bool) (x : LicenseYear) : List Finding :=
  let a := licenseOffset x
  let title := instructionIf true "Cannabis Equity Tax Credit."
  let authority := instructionIf a.ftbMayPrescribeOutsideAPA "Rules, guidelines and procedures outside the APA."
  [stateCreditBasis corporate ++ amountIf true a.taxCredit.earned,
   instructionIf (waiverQualified x) "Fee waiver or deferral approval qualifies including if funds-contingent.",
   instructionIf a.includeInJanuaryAndJulyLists "DCC lists January and July." ++
     instructionIf a.useDatabase "Database access for FTB satisfies listing.",
   awardUse (some a.current) (some 8),
   if corporate then title else authority,if corporate then authority else title,dateIf true ⟨2028,12,1⟩]

structure LicensedWorkforce where
  reservation : LicensedYear
  employees : List Compensation
  deriving Repr, ToJson, FromJson

def licensedEmployees (s : LicensedWorkforce) : LicensedYear :=
  {s.reservation with employer := {s.reservation.employer with payroll := s.employees.map recordPay}}

def qualifiedPayRows (corporate : Bool) (s : LicensedWorkforce) : List Finding :=
  let x := licensedEmployees s
  let t := x.employer
  let r := allowedEmployer x
  let ok := r.isSome
  let full := s.employees.filter (fun q => (recordPay q).withheldAtLeast35OrFullSalary)
  let wage := Incentives.qualifiedPayCents t
  let eligible := ok && x.completeRequest && Incentives.highRoad t
  [stateCreditBasis corporate ++ optionalAmount (r.map (·.1.earned)) ++
     reviewIf (!ok) "Supply 2025 wage, period, reservation, approval and allocation facts.",
   amountIf ok 250000,amountIf ok (250000-t.groupAlreadyApproved),
   instructionIf ok "Qualified workforce and eligible costs.",
   countIf ok full.length,
   countIf ok (full.filter (fun c => c.subjectToWithholding && c.averageWeeklyMinutes ≥ 35*60)).length,
   countIf ok (full.filter (·.fullTimeSalary515)).length,centsIf ok 1650,
   centsIf ok (taxedCosts x),centsIf ok wage,amountIf ok t.safetyServices,amountIf ok t.employeeDevelopment,
   instructionIf eligible "Qualified retail or microbusiness license and employee package.",
   instructionIf t.compensationAndGroupInsurance "Qualifying full-time compensation.",
   instructionIf t.compensationAndGroupInsurance "Employer group health coverage.",
   instructionIf t.eligibleEmployerRetirementBeyondCalSavers "Employer retirement or pension provision.",
   instructionIf t.type10Or12 "Type 10 or 12 license.",
   amountIf ok (20000000-x.statewidePreviouslyReserved-t.reserved),
   optionalDate t.filedReservation ++
     instructionIf (Incentives.reservation t) "Timely July reservation or qualifying post-July request.",
   instructionIf x.completeRequest "Prescribed information supplied.",
   amountIf eligible t.reserved,awardUse (r.map Prod.snd) (some 8),optionalAmount (r.map (·.1.reductionOfDeductibleCosts)),
   instructionIf ok "FTB may prescribe procedures outside the APA.",dateIf true ⟨2028,12,1⟩]

def twentyWorkers (minutes : Nat) : LicensedWorkforce :=
  ⟨reservedExample false,List.replicate 20 ⟨minutes,true,false,1800,1800*2475,500000⟩⟩

theorem transmission_begins_after_2025 :
    (lineCredit (powerGrid 2025)).proposed = 0 ∧ (lineCredit (powerGrid 2026)).proposed = 20000000 ∧
    (lineCredit (powerGrid 2026)).noDeductionOrEquityReturnOnPortion = 100000000 := by decide +kernel

theorem thirty_five_hours_activates_wage_component :
    (allowedEmployer (licensedEmployees (twentyWorkers 2099))).map (·.1.earned) = some 5000 ∧
    (allowedEmployer (licensedEmployees (twentyWorkers 2100))).map (·.1.earned) = some 50000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
