import TaxLaw.FilmOwnerSharesAndSales

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

def disclosureRowsFilm (p : Program) (x : LightAndCamera) : List Finding :=
  let a := x.application
  let c := x.ledger
  let modern := p == .third || p == .fourth
  let first := p == .first
  let fee := p == .fourth
  let penalty := jobsPenalty p x
  let ordinary := !first && x.stage.isNone
  let small := p == .second && x.screen.format == .independent
  let reduction := fun (q : Bool) => ratioIf (ordinary && q && penalty.1 > 0) penalty.1 penalty.2.1
  let check := instructionIf true
  let duties := instructionIf ordinary
  List.flatten [
    [instructionIf (!a.suppliesRequiredDataIncludingRegistration) "Withhold award pending CFC submissions.",
     check "Identify all qualified individuals.",check "Submit exact production dates.",
     amountIf true (grossScreenWages c),amountIf true (includedScreenWages c) ++
       instructionIf first "Report by qualified individual."],
    if modern then [amountIf true c.excludedCreativeTalent ++ check "Aggregate excluded talent statistics."] else [],
    [check "Supply US registration number.",amountIf true c.qualifiedCaliforniaPropertyAndServices,
     check "Substantiate qualified expenses.",check "Supply additional required materials."],
    if modern then [check "Provide workforce diversity data."] else [],
    if first then [] else [instructionIf a.careerReadinessComplete "Verify Career Readiness completion."],
    if modern then [instructionIf a.trainingFeePaid "Provide training fee evidence."] else [],
    if first then [] else
      [screenJobRatio p x ++ ratioIf (ordinary && a.estimatedCreditBeforeUplifts > 0)
        a.estimatedJobsWagesIncludingAllowedVendorAdjustment a.estimatedCreditBeforeUplifts,
       reduction (!small),instructionIf penalty.2.2 "Reject group applications for at least one year."],
    if p == .second then [reduction small] else [],
    if first then [] else [instructionIf (ordinary && a.reasonableCauseFound)
      "CFC accepted unforeseen cause outside taxpayer control. Waive jobs penalty."],
    if first then [check "CFC may regulate."] else if fee then
      [check "Adopt APA rules.",check "Cover additional credit and recurring allocation.",
       check "Establish procedures and applications.",
       ratioIf (x.screen.format != .independent) 50 10000,
       ratioIf (x.screen.format == .independent) 25 10000,
       ratioIf (x.grantRound.fiscalYear ≥ 2028 && x.screen.format != .independent) (careerRate p x) 10000,
       instructionIf (x.screen.format == .independent) "Exempt from fee increase.",
       check "GO-Biz preapproves material regulations.",check "No economic impact assessment required."]
    else
      [duties (if modern then "Career Pathways fee and nonprofit training program. Career Readiness continues."
         else "Implement Career Readiness through internships, outreach or service under APA."),
       duties "GO-Biz must approve material allocation, jobs ratio and reasonable cause rules.",
       countIf ordinary (if modern then 2020 else 2015) ++ duties "Emergency implementation authority.",
       duties "Emergency rules discretionary.",duties "No economic impact assessment required."],
    [instructionIf (!x.project.schedule.copyrightRegistered || !a.suppliesRequiredDataIncludingRegistration)
      "For missing copyright number, disallow and assess under §19051 until supplied."]
  ]

def filmApplicationRows (p : Program) (x : LightAndCamera) : List Finding :=
  let fy := x.grantRound.fiscalYear
  let w := filmYearInRound p fy
  let first := p == .first
  let second := p == .second
  let third := p == .third
  let fourth := p == .fourth
  let a := x.application
  let check := instructionIf true
  List.flatten [
    [check "CFC allocation responsibilities."],
    if first then [countIf w fy] else if second then
      [countIf (fy == 2015) 1,countIf (w && fy ≥ 2016) 2]
    else if third then [countIf w 2] else
      [countIf w 4,ratioIf w (screenBonus p x) 10000],
    [check "Written application.",amountIf true x.project.schedule.budgetWithQualifiedExpenditures,
     countIf true a.projectedPhotographyDays,check "Financing plan.",check "Workforce demographics."],
    if fourth then [] else [check "Known members of combined group."],
    if first || second then [check "Financial statements if available.",check "Identify partners or LLC members."] else [],
    if first then [check "LAO-only narrative on location decision and alternatives."] else
      [amountIf true a.estimatedJobsWagesIncludingAllowedVendorAdjustment,amountIf true a.estimatedCreditBeforeUplifts,
       check "Certify location decision influenced by credit and identify risk or alternatives."],
    if third || fourth then [check "Written harassment prevention policy."] else [],
    if third then [check "Demographics of excluded workers."] else [],
    if third || fourth then [check "Voluntary representation and outreach programs."] else [],
    [check "Supply further information required by CFC or FTB.",check "Adopt statutory allocation criteria.",
     instructionIf (completeScreenCosts p x) "Applicant meets project conditions."]
  ]
end TaxLaw.CorporateEarningsLaw
