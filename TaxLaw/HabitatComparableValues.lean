import TaxLaw.IncomeFromRestrictedProperty
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure HabitatTransfer where
  consideration : Nat
  assumedDebt : Nat
  valueOfImprovementsTransferred : Nat
  transferred : Nat
  outstanding : Nat
  bonaFide : Bool
  deriving Repr, ToJson, FromJson
def propertyConsideration (x : HabitatTransfer) :=
  x.consideration+x.assumedDebt-x.valueOfImprovementsTransferred
structure WildlifeHolding where
  areaTimes100 : Nat
  recentSameCountyContract : Bool
  undividedInterest : Bool
  corporateSharesOrMembership : Bool
  landPrincipalAsset : Bool
  transfers : List HabitatTransfer
  deriving Repr, ToJson, FromJson
def habitatSales (x : WildlifeHolding) :=
  x.transfers.filter (fun s => !x.corporateSharesOrMembership || s.bonaFide)
def usableHolding (x : WildlifeHolding) :=
  let cmp : RestrictedLand.Comparable := ⟨x.areaTimes100/100,0,x.undividedInterest,x.recentSameCountyContract⟩
  RestrictedLand.relevant cmp && (!x.corporateSharesOrMembership || x.landPrincipalAsset) &&
    !(habitatSales x).isEmpty
def saleToWhole (x : WildlifeHolding) : Option Rat := do
  let sales := habitatSales x
  guard (usableHolding x && x.areaTimes100>0 && sales.all (fun s =>
    s.transferred>0 && s.transferred≤s.outstanding &&
    (x.corporateSharesOrMembership || x.undividedInterest || s.transferred==s.outstanding) &&
    s.valueOfImprovementsTransferred≤s.consideration+s.assumedDebt))
  let shares := (sales.map (fun s => (s.transferred : Rat)/s.outstanding)).sum
  return ((sales.map propertyConsideration).sum : Nat)/shares
structure WildlifeLand where
  title : LandInstrument
  scheduleFourYears : Bool
  ownAreaTimes100 : Nat
  countySales : List WildlifeHolding
  noPriorExclusiveUseCountySales : Bool
  forbidCap : Bool
  value110_1 : Nat
  yearsBeforeEnd : Nat
  exclusiveHabitatRecreationAndPasture : Bool
  sale : Option Date
  canceled : Option Date
  ownerApplication : Bool
  ownerConsents : Bool
  nextLienValue : Nat
  deriving Repr, ToJson, FromJson
def wetlandSalesPrice (x : WildlifeLand) : Option Rat := do
  let sample := x.countySales.filter usableHolding
  let whole ← sample.mapM saleToWhole
  let area := (sample.map (·.areaTimes100)).sum
  guard (area>0)
  return whole.sum*100/area
def habitatEligible (x : WildlifeLand) :=
  identifiedHabitat x.title.use && recordedForLien x.title && x.yearsBeforeEnd>0 &&
    x.ownAreaTimes100>0 && x.scheduleFourYears
def habitatPhase (x : WildlifeLand) (average : Rat) :=
  let initial := average*x.ownAreaTimes100/100
  let phase := RestrictedLand.phase ⟨initial.num.natAbs,initial.den⟩ x.value110_1 (10-x.yearsBeforeEnd) 10
  (phase.top : Rat)/phase.bottom
def marshOnceRestricted (x : WildlifeLand) : Option Rat := do
  guard (habitatEligible x)
  if x.noPriorExclusiveUseCountySales then
    return x.value110_1
  let assessed := habitatPhase x (← wetlandSalesPrice x)
  return if x.forbidCap then assessed else min assessed x.value110_1
def habitatComparableRows (src : String) (x : WildlifeLand) : Plan RegionalEffect :=
  let contract := identifiedHabitat x.title.use
  let eligible := habitatEligible x
  let average := wetlandSalesPrice x
  let use := eligible && !x.noPriorExclusiveUseCountySales
  let price := marshOnceRestricted x
  let report := contract && x.exclusiveHabitatRecreationAndPasture && x.sale.isSome
  let canceled := contract && x.ownerApplication && x.ownerConsents && x.canceled.isSome
  let y := (x.canceled.getD x.title.lien).year+1
  ⟨src,[regionalRow use "County assessors and BOE surveys use recent county sales per acre." ++ optionPrice use average,
    regionalRow use "Smaller sales must be undivided interests." ++ x.countySales.flatMap (fun s => parcelTest (use && usableHolding s)),
    regionalRow use "Scale bona fide corporation or nonprofit sales to total value of single ownership." ++
      x.countySales.flatMap (fun s => optionPrice (use && s.corporateSharesOrMembership) (saleToWhole s)),
    optionPrice use (average.map (fun p => p*x.ownAreaTimes100/100)) ++
      seek (use && average.isNone) "Verify evidence, ownership fractions and acreage.",
    optionPrice (use && x.yearsBeforeEnd<10) (average.map (habitatPhase x)),
    deadlineOptionRow report (x.sale.map (California.Statute.plusDays 30)),
    measured canceled ((x.nextLienValue : Rat)*6/100) ++ startsOn canceled ⟨y,1,1⟩ ++
      dueOn canceled ⟨y,12,10⟩ ++ regionalRow canceled "Delinquent penalty under 2617 or 2704 as of December 10.",
    regionalRow eligible "426 nonrenewal discount excluded.",
    regionalRow (contract && !x.scheduleFourYears) "Four-year sales schedule prerequisite missing.",
    regionalAmount (eligible && !use) x.value110_1,
    regionalRow (eligible && !x.forbidCap) "Unrestricted 110.1 ceiling." ++ optionPrice eligible price]⟩
def waterfowlClub : WildlifeLand :=
  ⟨restrictedSite (.habitat ⟨17500,20,true,true,true⟩),true,17500,
   [⟨25000,true,false,true,true,[⟨5200000,100000,300000,2,20,true⟩]⟩,
    ⟨10000,true,false,false,false,[⟨34000000,0,0,1,1,true⟩]⟩],false,false,62000000,9,true,
   some ⟨2025,5,5⟩,none,false,false,62000000⟩
theorem waterfowl_share_and_phase :
    wetlandSalesPrice waterfowlClub = some 200000 ∧
    marshOnceRestricted waterfowlClub = some 37700000 ∧
    marshOnceRestricted {waterfowlClub with scheduleFourYears := false} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
