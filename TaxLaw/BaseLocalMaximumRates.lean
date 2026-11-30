import TaxLaw.FinancePopulationBasis
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive BaseAgency where
  | generalCity | charterCity | district | harbor | fireArea
  deriving DecidableEq, Repr, ToJson, FromJson
structure RateBase where
  taxable : Nat
  homeowners : Nat
  inventory : Nat
  deriving Repr, ToJson, FromJson
def RateBase.total (p : RateBase) := p.taxable+p.homeowners+p.inventory
-- Historical rates and values are restated in target-year units under sections 135 and 2260.5.
structure LocalMaximum where
  agency : BaseAgency
  formed : Date
  effective2263_1 : Date
  year : Nat
  charterOrEnablingPPM : Option Nat
  coversAllPurposes : Bool
  oldAuthorizedExcessActuallyLeviedPPM : Nat
  voterAdditionNotIncludedPPM : Nat
  calendarDistrict : Bool
  firstRatePPM : Nat
  secondRatePPM : Nat
  electLaterBaseYear : Bool
  couldNotEstablishUnder2263 : Bool
  directlyElected : Bool
  receivedResolution : Bool
  part3_5Elected : Bool
  structuralServiceInEitherBaseYear : Bool
  levied25643 : Bool
  established : Bool
  chosenYearCountyBases : List RateBase
  chosenYearTaxesAtFullCollection : List Nat
  deriving Repr, ToJson, FromJson
def historicalBound (enabled : Bool) :=
  regionalRow enabled "Chapter maximum only. Check constitutional authority and applicable fiscal-year rules."
def districtFloorPPM (year baseRate : Nat) := max baseRate (if year < 1981 then 300 else 75)
def oneDollarPPM (year : Nat) := if year < 1981 then 10000 else 2500
def localMaximumRows (src : String) (x : LocalMaximum) : Plan RegionalEffect :=
  let general := x.agency == .generalCity
  let charter := x.agency == .charterCity
  let harbor := x.agency == .harbor
  let district := harbor || x.agency == .district
  let old := district && x.formed.stamp < 19720101
  let add := x.voterAdditionNotIncludedPPM
  let stated := if x.coversAllPurposes then x.charterOrEnablingPPM else none
  let base := LevyAuthority.baseYears x.electLaterBaseYear x.firstRatePPM x.secondRatePPM
  let fallback := if harbor then districtFloorPPM x.year base else base
  let regular := LevyAuthority.prescribed stated fallback x.oldAuthorizedExcessActuallyLeviedPPM 0
  let calendar := if x.calendarDistrict then "Use selected 1972 or 1973 calendar rate." else "Use selected 1971–72 or 1972–73 fiscal rate."
  let value := (x.chosenYearCountyBases.map RateBase.total).sum
  let receipts := x.chosenYearTaxesAtFullCollection.sum
  let ratio := fun b => exactPercent (b && value>0) ((100 : Rat)*receipts/value) ++
    seek (b && value == 0) "Verify nonzero taxable and otherwise exempt district base."
  match src with
  | "2261.1" =>
    let able := x.agency == .fireArea && x.structuralServiceInEitherBaseYear && !x.levied25643
    ⟨src,[historicalBound able ++ ratio able,
      regionalRow (able && x.established) "Treat the protected unincorporated area as a 2216 special district throughout chapter."]⟩
  | "2262" =>
    ⟨src,[historicalBound (general || charter),
      ppmRow general (LevyAuthority.generalCity (oneDollarPPM x.year) x.firstRatePPM x.secondRatePPM add x.electLaterBaseYear),
      ppmRow charter (regular+add)]⟩
  | "2263" =>
    ⟨src,[historicalBound old, ppmRow (old && stated.isSome) regular,
      regionalRow (old && stated.isNone) calendar ++ ppmRow (old && stated.isNone) fallback,
      ppmRow old (regular+add)]⟩
  | "2263.4" =>
    let applies := harbor && stated.isNone
    ⟨src,[historicalBound applies ++ regionalRow applies calendar ++ ppmRow applies fallback, ppmRow applies (fallback+add)]⟩
  | "2263.1" =>
    let applies := district && x.formed.stamp ≥ 19720101 && x.formed.stamp < x.effective2263_1.stamp
    let need := applies && x.couldNotEstablishUnder2263
    let county := need && x.directlyElected
    let commission := need && !x.directlyElected
    ⟨src,[historicalBound applies,
      regionalRow county "District may apply by resolution to supervisors of county with district or major assessed value." ++
        regionalRow (county && x.receivedResolution) "Supervisors fix by resolution a rate sufficient for founding programs and services.",
      regionalRow commission "Council, supervisors or appointees may apply by resolution to county formation commission." ++
        regionalRow (commission && x.receivedResolution) "Hold hearing and set sufficient rate, following District Reorganization Act as practicable."]⟩
  | _ =>
    let active := district && x.part3_5Elected
    let statutory := x.charterOrEnablingPPM
    ⟨src,[historicalBound active ++ regionalRow active "Apply to district total value. Levy county rates under Part 3.5 independent of other article limits.",
      ppmRow (active && statutory.isSome) (statutory.getD 0),
      ratio (active && statutory.isNone), regionalRow active "Use chosen 1971–72 or 1972–73 totals.",
      regionalAmount active receipts,regionalAmount active value]⟩
def harborExample : LocalMaximum :=
  ⟨.harbor,⟨1969,2,4⟩,⟨1974,1,1⟩,1981,none,false,0,15,false,55,67,true,false,true,true,true,true,
   false,true,[⟨10000000,20000,10000⟩],[674]⟩
theorem harbor_quarter_basis :
    districtFloorPPM 1980 40=300 ∧ districtFloorPPM 1981 40=75 ∧ districtFloorPPM 1981 100=100 ∧
    oneDollarPPM 1981 * 4 = oneDollarPPM 1980 := by decide

structure LocalGrowth where
  previous : RateBase
  current : RateBase
  securedBase : Nat
  populationPPM : Int
  livingPPM : Int
  priorTimberYieldDistribution : Nat
  deriving Repr, ToJson, FromJson
def priorRateIncome (x : LocalGrowth) (rate : Rat) :=
  rate*x.previous.total + x.priorTimberYieldDistribution
def growthTarget (x : LocalGrowth) (rate : Rat) :=
  priorRateIncome x rate*(1000000+x.populationPPM+x.livingPPM)/1000000
def increase2266 (rate : Rat) (x : LocalGrowth) : Rat :=
  max 0 (growthTarget x rate - rate*x.current.total) / x.securedBase
structure GrowthMaximum where
  growth : LocalGrowth
  priorMaximumPPM : Nat
  nonCashDistrict : Bool
  district2263PPM : Nat
  countyEqualizedSecured1972 : RateBase
  charterTransferredBothToOwnCounty : Bool
  firstEffectiveYear : Bool
  boePriorUtilityFactor : Nat × Nat
  deriving Repr, ToJson, FromJson
def growthMaximumRows (src : String) (x : GrowthMaximum) : Plan RegionalEffect :=
  let p := x.growth
  let value := p.current.total
  let r := (x.priorMaximumPPM : Rat)/1000000
  match src with
  | "2266" =>
    let b := !x.nonCashDistrict
    let ok := b && p.securedBase>0
    let extra := increase2266 r p
    ⟨src,[historicalBound b,exactPercent ok (100*(r+extra)) ++ seek (b && !ok) "Check secured roll denominator.",
      exactPercent b (100*r),exactPercent ok (100*extra),
      measured b (r*value),measured b (growthTarget p r),measured b (priorRateIncome p r),
      regionalAmount b value,regionalRow ok "Maximum continues until altered under this chapter."]⟩
  | "2266.1" =>
    let b := x.nonCashDistrict
    let base := x.countyEqualizedSecured1972.total
    let maximum := (x.district2263PPM : Rat)*value/base
    ⟨src,[regionalRow b "Use county equalized secured rolls and this alternative. Section 2266 inapplicable.",
      ppmRow (b && base>0) maximum ++ seek (b && base == 0) "Check 1972–73 county roll.",
      ppmRow b x.district2263PPM, ppmRow (b && base>0) (maximum-x.district2263PPM),
      regionalAmount b value ++ regionalAmount b base]⟩
  | _ =>
    let b := x.charterTransferredBothToOwnCounty && x.firstEffectiveYear
    let factor := x.boePriorUtilityFactor
    ⟨src,[historicalBound b, exactPercent (b && factor.2>0) (100*r*factor.1/factor.2) ++
      seek (b && factor.2 == 0) "Check prior utility-roll factor."]⟩
def adjustedDistrictExample : GrowthMaximum :=
  ⟨⟨⟨10000000,0,0⟩,⟨9900000,100000,100000⟩,9800000,20000,30000,400⟩,
    3000,false,2400,⟨7000000,50000,100000⟩,true,true,(5,6)⟩
end TaxLaw.StateProcedureLaw
