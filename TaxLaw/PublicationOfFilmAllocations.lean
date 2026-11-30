import TaxLaw.AnnualCaliforniaScreenPools

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

def filmAuditsBeforeAward (p : Program) (x : LightAndCamera) : List Finding :=
  let amt := productionsCertified p x
  let check := instructionIf true
  let data := instructionIf x.application.suppliesRequiredDataIncludingRegistration
  let modern := p == .third
  let fourth := p == .fourth
  List.flatten [
    [check "CFC certifies allocations.",check "Establish verification before certification."],
    if modern then [amountIf true x.project.charges.qualified,
       data "Update workforce diversity.",data "Update demographics of excluded talent."]
    else if fourth then [data "Update application information.",
       instructionIf x.application.safetyEvaluationVerified "Labor Code §9152 final safety report."] else [],
    [check "Apply audit requirements before issuance."],
    if fourth then [] else [check "Require prior disclosure of other jurisdictions and incentives.",
      dateIf true ⟨if p == .first then 2009 else launch p,7,1⟩ ++
        check "Identify same-unit group productions for US release in prior year if available. Exclude earlier TV episodes.",
      check "Disclose incentives awarded elsewhere.",check "Multiple certifications may use one calendar-year report."],
    [optionalAmount amt ++ check "Certificate after completion, capped at verified and allocated amount."]
  ]

def deniedOrReusedAwards (p : Program) (x : LightAndCamera) : List Finding :=
  let old := p == .first || p == .second
  let r := x.grantRound
  let start := if p == .third then 2025 else 2030
  let unused := start ≤ r.fiscalYear && r.availableAfterRegularRounds
  let check := instructionIf true
  [check "Seek follow-up data from unsuccessful applicants.",check "Determine completion.",
   check "Find principal photography jurisdiction.",check "Identify outside incentives.",
   check "Supply application materials to LAO on request.",check "Treat information as confidential under §19542."] ++
    if old then [] else
      [dateIf true ⟨start,7,1⟩ ++ amountIf unused (r.discontinuedAward+r.unclaimedDifference),
       check "Count unused certification difference only once, across successor programs.",
       amountIf unused r.discontinuedAward,amountIf unused r.unclaimedDifference,
       amountIf unused (r.priorUnused+r.inheritedUnused),
       dateIf true (if p == .third then ⟨2022,1,1⟩ else ⟨2027,6,30⟩) ++
         check "CFC annual diversity report to Legislature."]

def publicationOfFilmAward (p : Program) (x : LightAndCamera) : List Finding :=
  let check := instructionIf true
  List.flatten [
    [check "Annually furnish named recipients, awards and partner or shareholder TINs to LAO, FTB and sales tax agency.",
     check "Post public information annually notwithstanding confidentiality.",
     countIf true x.application.projectedPhotographyDays ++
       check "Publish table of recipients, allocations, projected days, jobs and expenditures.",
     check "Provide staff narrative and production background."],
    if p == .third || p == .fourth then [check "Publish required diversity information."] else [],
    [check "Protect remaining application records."],
    if p == .first then [] else [check "Distribute local guide and Model Filming Ordinance. Publish local initiative list."]
  ]

def firstTwoPrograms (corp : Bool) (p : Program) (x : LightAndCamera) : List Finding :=
  List.flatten [earlyFilmEntries corp p x, disclosureRowsFilm p x,filmApplicationRows p x,
    filmRankingRows p x,filmAuditsBeforeAward p x,deniedOrReusedAwards p x,
    publicationOfFilmAward p x,firstTwoFilmPools p x]

def independentLateCarry : LightAndCamera :=
  {(ordinaryFilmProject .second) with
    creditYear := 2026, alreadyUsed := 1100000, participatingAffiliates := [⟨.self,true,false⟩]}

def independentLosses (wages : Nat) : LightAndCamera :=
  let x := ordinaryFilmProject .second
  {x with
    ledger := {x.ledger with withheld := wages,qualifiedCaliforniaPropertyAndServices := 7800000-wages}}

theorem carry_checks_affiliate_only_on_corporate_branch :
    (filmUseAfterSales true .second independentLateCarry).map (·.balance.used) = some 450000 ∧
    (filmUseAfterSales false .second independentLateCarry).map (·.balance.used) = some 0 ∧
    (filmUseAfterSales false .second independentLateCarry).map (·.balance.carried) = some 900000 := by decide +kernel

theorem extra_ten_points_above_thirty :
    productionsCertified .second (independentLosses 3440000) = some 2000000 ∧
    productionsCertified .second (independentLosses 3388000) = some 1180000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
