import TaxLaw.PublicationOfFilmAllocations

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

def soundstageSpecialRows (corp : Bool) (x : LightAndCamera) : List Finding :=
  let k := x.stage
  let i := k.getD (displacedLocation false)
  let s := i.request
  let t := s.studio
  let c := i.facility
  let modern := t.allocationDate.stamp ≥ 20250701
  let ownerTest := k.isSome && s.yearBeginning < 2025
  let r := k.bind studioSeasonCredit
  let yes := k.isSome
  let charge := (productionsCertified .third x).filter (fun _ => yes)
  let ok := charge.isSome
  let stage := instructionIf yes
  let fallback := x.application.successorAfterExhaustionOrSixthYear
  let series := x.screen.priorAnnualAward > 0
  let approved := instructionIf ok
  let good := r.isSome && soundTestIn s.yearBeginning t && s.pictureAndFinalReportAccepted
  let rate := fun b => ratioIf (good && b) (adjustedFilmingRate s) 100
  [optionalAmount charge ++ reviewIf (yes && !ok) "Verify allocation, labor, expenditures, stage and certification.",
   rate (!modern),
   rate modern,
   stage "Apply special definitions and §23698(b).",
   countIf yes (studioPeriod c),
   countIf yes c.stagesHere ++ countIf yes c.continuousCalendarYears,
   amountIf (yes && c.actualConstruction ≥ 25000000) c.actualConstruction,
   instructionIf (yes && constructionTests c.work && c.compliantThroughProject) "Meet §17053.99 through construction.",
   instructionIf (yes && c.permitAfterEffectiveDate) "New foundation or structural permit.",
   instructionIf (yes && c.coveredCompetesGrantToAffiliateOrSelf) "California Competes construction grant prevents certification.",
   instructionIf good "Qualifying studio production.",
   ratioIf yes t.inStageBP 10000,
   amountIf yes t.qualifyingStageWages,
   instructionIf ownerTest "Pre-2025 common ownership or lease condition.",
   ratioIf (ownerTest && t.commonOwnershipBP > 5000) t.commonOwnershipBP 10000,
   countIf (ownerTest && t.leaseYears ≥ 10) t.leaseYears,
   instructionIf (yes && t.certifiedPlanReportAndFacility) "Approved workplan.",
   stage "Pass-through and disregarded entities included.",
   stage "Submit special diversity workplan.",
   stage "Set workforce goals.",
   stage "Set goals for roles excluded from qualified wages.",
   stage "Describe strategies.",
   stage "Reflect California population broadly.",
   stage "CFC approves or rejects proposed plan.",
   instructionIf (yes && !s.pictureAndFinalReportAccepted) "No certification pending final diversity report.",
   approved "Document attainment in final report.",
   stage "CFC may audit final report.",
   rate true,
   ratioIf (good && s.workforceFinding) 2 100,
   ratioIf (good && s.excludedWageFinding) 2 100,
   stage "Develop criteria with GO-Biz.",
   stage "Apply specified general rules except ordinary award and jobs ratio.",
   stage "Apply designated application, verification, audit and information provisions.",
   stage "Studio rules control any conflict.",
   stage "Separate pool. Do not charge general cap.",
   dateIf ok x.certificateDate,
   amountIf yes (seasonLimit s) ++ amountIf yes (150000000-s.statewideOtherAllocations),
   instructionIf fallback "Qualified project lacking stage allocation may seek ordinary credit.",
   ratioIf (fallback && !series) 133 100,
   instructionIf (fallback && series) "Ordinary allocation for recurring series.",
   stage "Assume diversity criteria met when allocating.",
   instructionIf fallback "Use successor program where applicable.",
   instructionIf (fallback && !series) "Eligible to apply to successor.",
   instructionIf (fallback && series) "Required successor allocation.",
   instructionIf (ok && series) "Continue subsequent seasons while eligible within statutory limits.",
   countIf yes 6 ++ stage "CFC implementation within six months.",
   stage "Adopt studio certification procedure.",
   stage "Verify production requirements.",
   countIf yes 2023 ++ stage "Emergency authority for FY 2023–24.",
   stage "Adopt permanent implementing rules.",
   stage "No economic impact assessment required.",
   awardUse (((filmUseAfterSales corp .third x).filter (fun _ => yes)).map (·.balance)) (some 9),
   instructionIf (yes && c.work.allContractsRequireSkilledAndAllTiersUseIt) "Certify skilled and trained workforce requirement.",
   stage "Maintain continuous operation, maintenance and repair.",
   stage "Apply local prevailing wage and required benefits.",
   stage "Alternatively employ skilled and trained workforce.",
   stage "Annual labor cost certifications during credit allocation.",
   amountIf yes i.operatingPayroll,
   ratioIf yes t.qualifyingMaintenanceBP 10000 ++ shareIf yes (t.qualifyingMaintenanceBP*i.operatingPayroll) 10000,
   optionalAmount (r.map (·.2.2)) ++ optionalAmount charge,
   dateIf yes ⟨2023,1,1⟩,
   stage "Definition changes also cover previously certified studios and allocated productions.",
   instructionIf true "Exempt credit from RTC §41."]

def thirdScreenRows (corp : Bool) (x : LightAndCamera) : List Finding :=
  List.flatten [earlyFilmEntries corp .third x,disclosureRowsFilm .third x,filmApplicationRows .third x,
    filmRankingRows .third x,filmAuditsBeforeAward .third x,deniedOrReusedAwards .third x,
    publicationOfFilmAward .third x,recentFilmPools .third x,soundstageSpecialRows corp x]

def productionAtStudio (paidBP : Nat) : LightAndCamera :=
  let req := episode 2025 paidBP
  let grant := {req with
    role := .independent
    episodes := 1
    studio := {req.studio with periodAllocatedBeforeFringeTest := 2900000}}
  {(ordinaryFilmProject .fourth) with stage := some ⟨studioCase,grant,none,1000000⟩}

theorem operation_costs_control_credit :
    productionsCertified .third (productionAtStudio 7499) = some 0 ∧
    productionsCertified .third (productionAtStudio 7500) = some 1450000 ∧
    productionsCertified .third (productionAtStudio 9000) = some 2900000 := by decide +kernel

theorem entity_screening_exception :
    screenOwnership true .fourth {(ordinaryFilmProject .fourth) with owner := .sEntity} = some 0 ∧
    screenOwnership true .third {(productionAtStudio 9000) with owner := .sEntity} = some 966667 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
