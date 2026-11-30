import TaxLaw.CompanyBusinessTests
import TaxLaw.ResearchAcrossEditions
import TaxLaw.ShareLeasesAndFutureInterests
import TaxLaw.BusinessStartAndDisposal
import TaxLaw.TimberAndRestoration
import TaxLaw.FarmingAndLandCosts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw ExpenseLaw

def localResearchRows (p : Experiment) : List Finding :=
  let ca := experimentCost .beforeTCJA p
  [instructionIf ca.isSome "California cumulative §174 recovery through this period." ++ optionalAmount (ca.map (·.1)),
   instructionIf ca.isSome "Use §24916(a) for basis. Remaining balance follows." ++ optionalAmount (ca.map (·.2)),
   instructionIf true "Use §§24349 through 24356 for depreciable property.",
   instructionIf (p.taxYearOfCost≥2022) "Exclude the TCJA §13206(a) mandatory amortization regime."]

def affiliateTermRows (p : LeasePeriod × Bool) : List Finding :=
  let x := p.1
  let q := futureBasis x
  [optionalAmount (q.map (·.1)) ++
    balanceIf q.isSome (-((q.map (·.2.1)).getD 0 : Int)) ++ optionalAmount (q.map (·.2.2)),
   instructionIf (x.createdOrAcquired.stamp>19891002 && !p.2)
     "Apply franchise, trademark and trade-name changes absent a continuously binding October 2, 1989 contract.",
   instructionIf (x.createdOrAcquired.stamp>19890727 && x.endOfYear.stamp>19890727)
     "Apply §167(e) denial, term-basis reduction and any allowed remainder-basis increase."]

def cleanupCostRows (company : Bool) (x : Improvement.Cleanup) : List Finding :=
  let old := x.year<2004
  let result := cleanup198 true x
  let modifications := if company then
    [instructionIf true "Use §§24349 through 24355 for §198(b)(2).",
     instructionIf true "Use §24442 for §198(f)."] else []
  [optionalAmount result] ++ modifications ++
    [instructionIf old "Pre-2004 payment or accrual.",
     instructionIf (old && x.federalElection) "Federal election controls qualifying outlays.",
     amountIf (old && !x.federalElection) 0,
     instructionIf true (if company then "Draw no inference for pre-enactment periods." else "Draw no inference for years beginning before 1998."),
     instructionIf true "Disregard the §198(h) sunset.",
     amountIf (!old) 0]

def pollutionCostRows (p : FacilityMonth) : List Finding :=
  let q := siteDeduction true p
  [shareIf q.isSome ((q.map (·.allowanceNumerator)).getD 0) ((q.map (·.denominator)).getD 1) ++
     reviewIf q.isNone "Verify eligibility, amortization period and certifying authorities.",
   amountIf (!p.plant.inCalifornia) 0,
   instructionIf true (if p.plant.controlsAirRatherThanWater then "State Air Resources Board certifies." else
     "State Water Resources Control Board certifies.")]

def timberCostRows (p : Improvement.Timber) : List Finding :=
  let q := trees true p
  [optionalAmount (q.map (·.1)) ++ optionalAmount (q.map (·.2)),
   amountIf (!p.qualifiedCommercialTimberUS || !p.inCalifornia) 0]

def fertilizerCostRows (p : ConditionLand) : List Finding :=
  [amountIf true (ExpenseLaw.tillage p),
   instructionIf p.facts.taxpayerOrTenantUsedInFarmingBeforeOrWhenIncurred "Crop or livestock use by taxpayer or tenant before or by cost date.",
   instructionIf (p.prescribedFilingByExtendedReturnDate && p.facts.elected && !p.revokedWithConsent)
     "Prescribed election by extended deadline persists absent consent."]

def cooperativeUnitRows (p : Dwelling.Stock) : List Finding :=
  let q := (housingAllocation p).join
  [optionalAmount (q.map (·.jointCeilingBeforeOtherLimits)) ++ optionalAmount (q.map (·.depreciation)) ++
     optionalAmount (q.map (·.carryDepreciation)) ++ optionalAmount (q.map (·.cannotExpenseIncreaseBasis)),
   instructionIf (q.any (·.dwellingExchangeNoRecognition)) "Apply PL 100-647 §6282(b) as part of TRA 1986 §631. Qualifying distribution escapes recognition."]

def openingExpenseRows (x : StartupFacts) : List Finding :=
  let result := beginTrade true x
  let charge := result.bind (·.thisPeriod)
  [optionalAmount (charge.map (·.immediate)) ++
     shareIf charge.isSome ((charge.map (·.yearlyNumerator)).getD 0) ((charge.map (·.monthsDenominator)).getD 180) ++
     shareIf result.isSome ((result.map (·.extraLoss180ths)).getD 0) 180,
   instructionIf result.isSome "Use §§24344, 24345, 24347 and 24365 in testing §195. Eligible pool follows." ++
     optionalAmount (result.map (·.eligiblePool))]

theorem local_foreign_research_and_cleanup :
    experimentCost .beforeTCJA (projectYear 2025 true) = some (30000,0) ∧
    experimentCost .foreign (projectYear 2025 true) = some (1000,29000) ∧
    cleanup198 true (cleanupIn 2004) = some 0 ∧ cleanup198 false (cleanupIn 2004) = some 35000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
