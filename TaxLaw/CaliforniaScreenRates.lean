import TaxLaw.EmploymentInFilmProjects

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

def filmRateRows (corp : Bool) (p : Program) (x : LightAndCamera) : List Finding :=
  let s := x.project.charges
  let first := p == .first
  let second := p == .second
  let third := p == .third
  let n := productionsCertified p x
  let approved := n.isSome
  let f := x.screen.format
  let high := expandedScreen p x
  let limit := screenExpenseCeiling p x
  let cap := fun (pass : Bool) => if !third then [amountIf pass limit] else
    [amountIf (pass && !high) limit,amountIf (pass && high) limit]
  let k := s.typeOfWork
  let normal := k == .feature || (k == .laterRelocation && !first)
  let run := approved && x.stage.isNone
  let rate := fun (apply : Bool) => ratioIf (run && apply) (filmBase p k) 100
  let supplement := run && normal
  let five := fun t => shareIf supplement t 20
  let remote := s.remoteOriginal+(if second then s.localResidentRemoteWages else 0)
  let extra := instructionIf supplement
  List.flatten [
    [stateCreditBasis corp ++ optionalAmount n ++
       reviewIf (!approved) "Check category, schedule, claim records, eligible expense ledger, approval and certificate.",
     dateIf approved x.certificateDate ++ countIf approved x.certificateYear,amountIf approved s.certified],
    if first || second then [] else
      List.flatten [[amountIf approved (min limit s.qualified)],cap (f == .feature || f == .animatedFilm),
        cap (f == .limitedSeries),cap (f == .series || f == .relocated || f == .pilot || f == .competition),
        [amountIf (f == .independent) limit]],
    [rate true,rate normal,rate (if first then !normal else k == .firstRelocation)],
    if first then [] else
      [rate (k == .independent),five (min s.qualified limit),five remote,
       extra "Outside-zone definitions.",extra "Preproduction through original photography.",
       extra "Thirty-mile Los Angeles zone and statutory inclusions.",
       extra "Principal photography and reshoots of original footage.",amountIf supplement remote],
    if second then [five s.musicInState] else [],
    if first then [] else [five s.qualifiedVisual],
    if first || second then [] else
      [shareIf (run && k != .firstRelocation) s.localResidentRemoteWages 10,
       shareIf (run && k == .firstRelocation) s.localResidentRemoteWages 20]
  ]

def screenJobRatio (p : Program) (x : LightAndCamera) : Finding :=
  let base := preUpliftCredit p x
  ratioIf (base > 0 && x.stage.isNone) (10*includedScreenWages x.ledger+qualifiedVendorUplift p x) (10*base)

def definitionsOfScreenWork (p : Program) (x : LightAndCamera) : List Finding :=
  let check := instructionIf true
  let first := p == .first
  let independent := x.screen.format == .independent && kindOfProduction p x
  let own := fun b => ratioIf (independent && b) x.project.category.publicOwnershipBP 10000
  let c := x.ledger
  let dollars := amountIf true
  List.flatten [
    [check "Use production and taxpayer definitions.",check "Exclude merchandising ancillary rights.",
     dollars x.project.category.budgetPerFeatureOrEpisode,check "Exclude clip use from another picture.",
     dollars x.project.charges.certified],
    if p == .fourth then [instructionIf x.application.workplanChecklist "CFC diversity checklist."] else [],
    [dollars (deductibleCrewBenefits c),dollars c.pension,dollars c.accidentHealth,dollars c.lifeDisability,
     check "Count wages and benefits once.",own (p != .third || !expandedScreen p x)],
    if p == .third then [own (expandedScreen p x)] else [],
    if first then [] else [screenJobRatio p x],
    [check "Exclude distribution and licensing rights.",check "Exclude exploitation in a new medium."],
    if first then [] else [instructionIf (x.screen.format == .pilot) "Proposed series initial episode."],
    [check "Editing, sound, visual effects and finishing are postproduction.",
     check "Exclude release prints and shipping.",check "Preproduction begins with physical preparation after funding.",
     check "Principal photography is filming.",check "Production period runs through postproduction.",
     dollars c.qualifyingLoanOut],
    if first then [] else [dollars (includedScreenWages c+c.qualifiedCaliforniaPropertyAndServices)],
    [dollars (includedScreenWages c),dollars (c.excludedFamily+c.excludedFivePercentOwners),
     dollars c.excludedFamily,dollars c.excludedFivePercentOwners]
  ]

def screenFormatRows (p : Program) (x : LightAndCamera) : List Finding :=
  let f := x.screen.format
  let t := x.project.schedule
  let valid := kindOfProduction p x && t.publicDistributionAndGenreAllowed
  let accepted := fun k => amountIf (f == k && valid) x.project.category.budgetPerFeatureOrEpisode
  let expansion := expandedScreen p x
  let series := amountIf (valid && f == .series && expansion) x.project.category.budgetPerFeatureOrEpisode
  let old := p == .first || p == .second
  List.flatten [
    [instructionIf valid "Eligible production for general public distribution.",
     accepted .feature,accepted .limitedSeries ++ accepted .televisionMovie],
    if p == .fourth then [] else
      [instructionIf (valid && f == .series && (p != .third || x.screen.shortestMinutes > 40))
       "Qualifying new television series."],
    [accepted .independent,accepted .relocated],
    if p == .first then [] else if p == .third then
      [countIf (valid && f == .pilot && x.screen.shortestMinutes > 40) x.screen.shortestMinutes,
       countIf (valid && expansion && f == .pilot) x.screen.shortestMinutes]
    else [accepted .pilot],
    if old then [] else [series,accepted .animatedFilm,accepted .competition],
    [instructionIf (shootingTerms p x) "Meets schedule and location tests.",
     ratioIf (7500 ≤ t.daysHereBP) t.daysHereBP 10000 ++ ratioIf (7500 ≤ t.costsHereBP) t.costsHereBP 10000,
     countIf t.completedWithinThirtyMonths 30,
     instructionIf t.copyrightRegistered "US copyright registered.",
     countIf true (maximumDelay p t) ++ instructionIf (p != .first && preventedByListedCause t.directObstacle)
       "Listed prevention excuses late commencement."],
    if p != .fourth then [] else
      [instructionIf (reopenedSeason p t) "Prior season does not trigger early-start bar.",
       instructionIf x.screen.secondCaliforniaSeasonWithDeniedFirstAfterJune2025 "Second California season may apply.",
       ratioIf x.application.successorAfterExhaustionOrSixthYear x.screen.editingAndPostSoundHereBP 10000,
       instructionIf x.application.successorAfterExhaustionOrSixthYear "Apply editing and sound rule to §23698(k)(8)(G) successor.",
       instructionIf x.application.workplanChecklist "Checklist supplied."],
    [amountIf true (grossScreenWages x.ledger),instructionIf (!t.publicDistributionAndGenreAllowed) "Exclude disallowed content or distribution."],
    if p == .first then [amountIf true (includedScreenWages x.ledger+x.ledger.qualifiedCaliforniaPropertyAndServices)] else []
  ]
end TaxLaw.CorporateEarningsLaw
