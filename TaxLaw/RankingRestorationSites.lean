import TaxLaw.AllocationOfHistoricSites

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

def rankingApplications (x : HistoricBuildingCosts) : List Finding :=
  let s := x.application
  let a := s.getD (applicationWindow 1)
  let evidence := s.isSome && a.siteControlAndRegisterDocuments
  let estimate := s.isSome && a.estimatesAndFinancingGapShown
  [instructionIf true "Request CTCAC allocation with Historic Preservation.",
   instructionIf s.isSome "Provide evidence to both agencies.",
   countIf evidence x.county,instructionIf evidence "Site listed on California Register.",
   countIf estimate a.housingUnits,amountIf estimate a.expenditures,
   instructionIf estimate "Financing gap requires the credit.",
   countIf (s.isSome && a.plansStartDaysAfterAward ≤ 180) a.plansStartDaysAfterAward,
   instructionIf (s.isSome && a.attestsIncomplete) "Project incomplete at application."]

def scheduledHistoryRows (x : HistoricBuildingCosts) : List Finding :=
  let r := x.application.bind scheduleProject
  let a := x.application.getD (applicationWindow 1)
  let county := historicRegion x.county
  let pool := x.appropriatedNewProgram+x.unallocatedLastYear
  let allocation := fun (k : Nat) => shareIf (county == some k) (if k==3 then pool else 2*pool) 5
  let notice := fun (n : Nat) =>
    let ok := r.isSome && a.application.month == n
    countIf ok ((r.map (·.evaluationWindow.1)).getD 0) ++ countIf ok ((r.map (·.evaluationWindow.2)).getD 0) ++
      countIf ok ((r.map (·.announceBy)).getD 0)
  [instructionIf true "Historic Preservation acts with CTCAC.",instructionIf true "Implement jointly.",
   amountIf true pool,optionalAmount (r.map (·.score)),amountIf r.isSome a.expenditures,
   amountIf r.isSome (600000*a.housingUnits),
   instructionIf r.isSome "Target north and south 40% each, central 20%, as feasible.",
   reviewIf county.isNone "Resolve California county.",allocation 1,allocation 2,allocation 3,
   preservationCertificate x.taxpayer,
   countIf true 2,notice 8,notice 2,dateIf true ⟨2027,8,1⟩,
   shareIf (r.any (·.inSmallTwentyPercentPool)) pool 5,
   instructionIf true "Certify allocated credits.",
   dateIf true ⟨x.calendarYearOfAllocation,12,1⟩ ++ instructionIf true "Annual list of taxpayers, TINs and amounts to FTB."]

def historicSecondRows (corp : Bool) (x : HistoricBuildingCosts) : List Finding :=
  let s := x.taxpayer
  let g := historicBuildingClaim true corp x
  let check := instructionIf true
  let report := if corp then [] else
    [check "Apply §41 declarations for both parts.",check "Defray cost and preserve cultural significance.",
     check "Measure count of recipients and value of awards.",
     dateIf true ⟨2028,6,1⟩ ++ check "Historic Preservation reports both indicators annually under Government Code §9795.",
     check "Report exempt from §19542."]
  List.flatten [
    [stateCreditBasis corp ++ optionalAmount (g.map (·.claimed.earned)) ++
       reviewIf g.isNone "Confirm funding, application schedule, dates and taxpayer cap.",
     ratioIf true 20 100,amountIf true (5000000-s.otherFutureCreditsOfTaxpayer),
     check "Apply statutory site and project definitions.",
     instructionIf s.inStateHistoricAndOnCaliforniaRegister "California registered §47(c)(3) structure.",
     countIf true s.site.housingUnits ++ check "Habitable single-family units with living, sleeping, cooking and eating facilities.",
     preservationExpenses s,check "Disregard TCJA §13402(b)(1)(B)."],
    rankingApplications x,
    preservationTaxRows s g,
    preservationAdministration false x,
    scheduledHistoryRows x,
    preservationSaleRules corp x,
    report,
    [dateIf true ⟨2032,12,1⟩]
  ]

def rankedHistory (home future : Bool) : HistoricBuildingCosts :=
  let site := listedSite home future
  let adjusted := if future then {site with site := {site.site with placed := 2029}} else site
  let request := if future then some {(applicationWindow 28) with expenditures := 140000, housingUnits := 1} else none
  ⟨adjusted,if future then 2028 else 2025,75,request,12,16000,0,100000,8300000,false,false,none,none,0⟩

theorem residential_and_sunset :
    (historicBuildingClaim false false (rankedHistory true false)).map (·.reduceBasis) = some 25000 ∧
    (historicBuildingClaim false true (rankedHistory true false)).map (·.reduceBasis) = some 0 ∧
    (historicBuildingClaim true true (rankedHistory false false)).map (·.reduceBasis) = some 0 ∧
    (historicBuildingClaim true true (rankedHistory false true)).map (·.reduceBasis) = some 10000 := by decide +kernel

theorem application_leap_day_excluded :
    (scheduleProject (applicationWindow 28)).map (·.score) = some 4899999 ∧
    scheduleProject (applicationWindow 29) = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
