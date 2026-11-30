import TaxLaw.LocalAppealWindows
import TaxLaw.FinancePopulationBasis
import TaxLaw.MarketEvidence
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure Homesite where
  oneFamily : Bool
  ownerPrincipalAtLien : Bool
  neededForUse : Bool
  exclusiveSingleFamily : Bool
  agriculturalAllowingHouse : Bool
  appraisedLand : Nat
  houseSite : Nat
  deriving Repr, ToJson, FromJson
def homesiteRows (src : String) (x : Homesite) : Plan RegionalEffect :=
  let occupied := x.oneFamily && x.ownerPrincipalAtLien
  let restricted := occupied && x.neededForUse && (x.exclusiveSingleFamily || x.agriculturalAllowingHouse)
  ⟨src,[regionalAmount restricted (min x.houseSite x.appraisedLand),parcelTest occupied]⟩
structure DeveloperCosts where
  limitedMarket : Bool
  uniqueDesign : Bool
  specialMaterials : Bool
  restrictiveLayout : Bool
  costMethod : Bool
  directCosts : List Nat
  indirectCosts : List Nat
  expectedRecovery : Nat
  fairMarketValue : Nat
  marketEvidenceOfProfit : Bool
  marketEvidenceAgainstFullOffset : Bool
  deriving Repr, ToJson, FromJson
def developerRows (src : String) (x : DeveloperCosts) : Plan RegionalEffect :=
  let special := x.limitedMarket && (x.uniqueDesign || x.specialMaterials || x.restrictiveLayout)
  let cost := x.directCosts.sum + x.indirectCosts.sum
  let covered := special && x.costMethod
  let supported := x.marketEvidenceOfProfit && x.marketEvidenceAgainstFullOffset
  ⟨src,[regionalRow covered (if supported then "May include supported profit component." else "Exclude developer profit."),
    regionalRow covered "Market proof must address deterioration and economic obsolescence.",
    regionalRow covered "Two alternative profit measures.",regionalAmount covered (x.expectedRecovery-cost),
    measured covered ((x.fairMarketValue : Rat)-cost),regionalAmount covered cost,parcelTest special]⟩
structure PipelineAggregation where
  year : Nat
  -- One county and taxpayer. Primary keys, assessment, individual base, use of method 401.10(a).
  interests : List (Nat × Nat × Nat × Bool)
  appealed : List Nat
  authorized : Bool
  undividedAppeal : Bool
  taxpayerRequest : Option Nat
  deriving Repr, ToJson, FromJson
def challengedSegments (x : PipelineAggregation) :=
  x.authorized && !x.undividedAppeal && !x.appealed.isEmpty &&
    x.appealed.all (fun id => x.interests.any (fun a => a.1==id && !a.2.2.2))
def countyConduitRows (src : String) (x : PipelineAggregation) : Plan RegionalEffect :=
  let roll := x.year≥1995
  let (value,bases) := CountyMarket.wholeCounty (x.interests.map fun a => (a.2.1,a.2.2.1))
  ⟨src,[regionalRow roll "One countywide parcel per taxpayer. Maintain these separate 110.1 bases in input order." ++
      regionalAmount roll value ++ bases.flatMap (regionalAmount roll),
    parcelTest (roll && challengedSegments x) ++
      regionalRow roll "For off-method appeals identify individual interests. Retain identifying records for five calendar years." ++
      regionalRow (roll && x.taxpayerRequest.any (fun i => x.interests.any (fun a => a.1==i))) "Provide requested segment information."]⟩
structure PercentGood where
  tangibleOrTradeFixture : Bool
  replacementOrReproduction : Bool
  separateBoeFactors : Bool
  firstAcquiredNew : Option Bool
  useAverage : Bool
  newBp : Nat
  usedBp : Nat
  minimumBp : Option Nat
  minimumSupported : Bool
  cost : Nat
  deriving Repr, ToJson, FromJson
def usableCostFactor (x : PercentGood) : Option Rat := do
  guard (x.tangibleOrTradeFixture && x.replacementOrReproduction && x.separateBoeFactors)
  guard (x.minimumBp.isNone || x.minimumSupported)
  let bp ← match x.firstAcquiredNew,x.useAverage with
    | some condition,false => some ((if condition then x.newBp else x.usedBp : Nat) : Rat)
    | none,true => some (((x.newBp : Rat)+x.usedBp)/2)
    | _,_ => none
  return max bp (x.minimumBp.getD 0 : Nat)
def percentGoodRows (src : String) (x : PercentGood) : Plan RegionalEffect :=
  let applies := x.tangibleOrTradeFixture && x.replacementOrReproduction
  let split := applies && x.separateBoeFactors
  let rate := usableCostFactor x
  ⟨src,[parcelTest applies ++ exactPercent rate.isSome (rate.getD 0/100) ++
    measured rate.isSome (rate.getD 0*x.cost/10000),
    regionalRow (split && x.firstAcquiredNew.isSome) "Separate new and used factors. Averaging barred.",
    regionalRow (split && x.firstAcquiredNew.isNone) "May average for unreported initial condition.",
    seek (applies && x.minimumBp.isSome && !x.minimumSupported) "Justify minimum percent good before using it."]⟩
inductive FactorIndustry where
  | nonproductionComputer | semiconductorManufacturing | biopharmaEquipmentOrFixtures | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure StudiedFactor where
  category : FactorIndustry
  appropriation2005_06 : Bool
  studyPerformed : Bool
  updateWarranted : Bool
  appliedStudyAsInstructed : Bool
  reviewed : Date
  lien : Date
  rebutted : Bool
  calculated : Nat
  deriving Repr, ToJson, FromJson
def withinFactorLife (x : StudiedFactor) :=
  x.reviewed.valid && x.lien.valid && Procedure.withinMonths x.reviewed 72 x.lien
def industryStudyRows (src : String) (x : StudiedFactor) : Plan RegionalEffect :=
  let category := x.category != .other
  let presumed := category && x.appliedStudyAsInstructed && withinFactorLife x
  ⟨src,[regionalRow x.appropriation2005_06 "BOE studies annual valuation factors with assessor association and three industries.",
    parcelTest x.appropriation2005_06,
    regionalRow x.studyPerformed (if x.updateWarranted then "Publish updated factors." else "Keep existing factors."),
    regionalRow presumed "Rebuttable presumption of full cash value." ++ regionalAmount (presumed && !x.rebutted) x.calculated,
    regionalRow presumed "Assessor or taxpayer may offer contrary evidence.",parcelTest (withinFactorLife x)]⟩
def usedFixture : PercentGood := ⟨true,true,true,none,true,5001,4000,some 1100,true,13000⟩
def reviewedAge : StudiedFactor :=
  ⟨.semiconductorManufacturing,true,true,false,true,⟨2019,1,1⟩,⟨2025,1,1⟩,false,15000000⟩
theorem factor_and_review_age :
    usableCostFactor usedFixture = some (9001/2) ∧
    usableCostFactor {usedFixture with firstAcquiredNew := some false} = none ∧
    withinFactorLife reviewedAge = true ∧
    withinFactorLife {reviewedAge with reviewed := ⟨2018,12,31⟩} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
