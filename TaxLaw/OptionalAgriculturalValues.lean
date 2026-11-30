import TaxLaw.HabitatComparableValues
import TaxLaw.ExpiringLandAgreements
import TaxLaw.TimberHarvestStreams
import TaxLaw.SiteValueOfTimber
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive OptionalFarmCategory where
  | prime16142 (parcel : IncomeCapitalization)
  | rangeland (parcel : IncomeCapitalization) (quality : RestrictedLand.RangeQuality)
  | other16142 (parcel : IncomeCapitalization)
  | migratoryWaterfowl (habitat : WildlifeLand)
  deriving Repr, ToJson, FromJson
def countyClass : OptionalFarmCategory → RestrictedLand.OptionalClass
  | .prime16142 _ => .prime16142 | .rangeland _ q => .range q
  | .other16142 _ => .other16142 | .migratoryWaterfowl _ => .waterfowl
def preOptionValue : OptionalFarmCategory → Option Rat
  | .migratoryWaterfowl w => marshOnceRestricted w
  | .prime16142 x | .rangeland x _ | .other16142 x => do
    guard (williamsonContract x.title.use || earlyLandAgreement x.title)
    return ← incomeUnderRestriction x
structure FarmOption where
  parcel : OptionalFarmCategory
  jurisdictionAdoptedForClass : Bool
  uniformBp : Nat
  unadjustedBase110_1 : Nat
  costOfLivingChangesBp : List Int
  requestedDemonstration : Bool
  provedCharacteristics : Bool
  deriving Repr, ToJson, FromJson
def costAdjustedBase (x : FarmOption) : Option Rat := do
  guard (x.costOfLivingChangesBp.all (fun change => change≥-10000))
  return x.costOfLivingChangesBp.foldl (fun (a : Rat) (p : Int) =>
    a*(10000+(min p 200 : Int))/10000) (x.unadjustedBase110_1 : Rat)
def cappedFarm (x : FarmOption) : Option Rat := do
  guard x.jurisdictionAdoptedForClass
  let floor ← RestrictedLand.leastBP (countyClass x.parcel)
  guard (x.uniformBp≥floor)
  return min (← preOptionValue x.parcel) ((← costAdjustedBase x)*x.uniformBp/10000)
def localFarmRows (src : String) (x : FarmOption) : Plan RegionalEffect :=
  let adopt := x.jurisdictionAdoptedForClass
  let price := cappedFarm x
  let prime := if let .prime16142 _ := x.parcel then true else false
  let range := if let .rangeland _ quality := x.parcel then some quality else none
  let secondary := if let .other16142 _ := x.parcel then true else false
  let wet := if let .migratoryWaterfowl _ := x.parcel then true else false
  let ceiling := fun b (pct : Rat) => exactPercent (adopt && b) pct ++ optionPrice b price
  let yes := fun (f : RestrictedLand.RangeQuality → Bool) => parcelTest (range.any f)
  let request := range.isSome && x.requestedDemonstration
  ⟨src,[regionalRow adopt "Local option. Class minimum uniform percentage and capped valuation follow." ++
      seek (adopt && price.isNone) "Verify qualifying land, class floor, assessment and annual adjustment.",
    ceiling prime 70,ceiling range.isSome 80,yes RestrictedLand.primeRange,
    yes (fun q => q.soilInches≥12),yes (·.fineLoamThroughClay),yes (·.rapidToSlow),
    yes (fun q => q.waterInchesTimes10≥25),yes (fun q => q.slopeBP<3000),yes (fun q => q.frostFreeDays≥80),
    yes (fun q => q.precipitationInchesTimes10≥100),yes (fun q => q.acresPerUnitTimes100<1700),
    regionalRow request "Owner must demonstrate prime rangeland criteria." ++
      seek (request && !x.provedCharacteristics) "Obtain proof before relying on classification.",
    ceiling secondary 90,ceiling wet 90]⟩

inductive HabitatAlternative where
  | agriculture (p : IncomeCapitalization)
  | optionalCap (p : FarmOption)
  | commercialTimber (p : OpenTimber)
  | nonrenewal (p : ExpiringProperty)
  | productionZone (p : TimberSchedule)
  deriving Repr, ToJson, FromJson
def habitatAlternativeValue : HabitatAlternative → Option Rat
  | .agriculture x => if openIncomeUnit x then incomeUnderRestriction x else none
  | .optionalCap x => cappedFarm x
  | .commercialTimber x => (forestCashValue x).map (fun v => v*x.assessmentRatioBp/10000)
  | .nonrenewal x => if historicalUnit x.annual then none else
      (expirationValue x).map (assessmentPortion x.annual)
  | .productionZone x => (timberUseCents x).map (fun (n : Nat) => (n : Rat))
structure GovernmentHabitat where
  restrictedBy : HabitatAuthority
  ownerRequested : Bool
  enrolled423_8 : Bool
  ownerConsents : Bool
  under402_1 : Nat
  alternative : Option HabitatAlternative
  deriving Repr, ToJson, FromJson
def habitatMinimum (x : GovernmentHabitat) : Option Rat := do
  guard (x.restrictedBy != .none && x.enrolled423_8)
  let basic : Rat := x.under402_1
  if let some t := x.alternative then return min basic (← habitatAlternativeValue t)
  return basic
def designatedHabitatRows (src : String) (x : GovernmentHabitat) : Plan RegionalEffect :=
  let required := x.restrictedBy != .none && x.ownerRequested
  let price := habitatMinimum x
  ⟨src,[regionalRow required "Enroll even below acreage threshold.",
    regionalRow (required && x.restrictedBy == .stateOrSubdivision) "Enroll with restricting state entity or subdivision.",
    regionalRow (required && x.restrictedBy == .federal) "Enroll with city or county of jurisdiction.",
    optionPrice true price ++ seek (x.enrolled423_8 && price.isNone) "Verify legal restriction and applicable competing estimate.",
    regionalRow (!x.ownerConsents) "These provisions confer no power to restrict lawful use without consent.",
    regionalRow true "Consider legally established restrictions under 422, 422.5 or 402.1 independently of habitat enrollment."]⟩
def optedRange (slope : Nat) : FarmOption :=
  let pasture := {orchardCash with income := {orchardCash.income with perennial := false}}
  ⟨.rangeland pasture ⟨12,true,true,25,slope,80,100,1699⟩,true,8000,100000000,[310],true,true⟩
def federalReserve : GovernmentHabitat :=
  ⟨.federal,true,true,true,88000000,some (.optionalCap (optedRange 2999))⟩
theorem slope_and_habitat_priority :
    cappedFarm (optedRange 3000) = none ∧
    habitatMinimum federalReserve = some 81600000 ∧
    habitatMinimum {federalReserve with under402_1 := 81000000} = some 81000000 := by decide +kernel
end TaxLaw.StateProcedureLaw
