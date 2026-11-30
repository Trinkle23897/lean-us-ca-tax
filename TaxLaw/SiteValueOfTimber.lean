import TaxLaw.MarketLimitsOnCost
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open RestrictedLand (Region Grade)

structure TimberClassification where
  eventualForestHarvest : Bool
  nurseryStock : Bool
  chapter51100Zone : Bool
  boardAppointedStanding : Bool
  boeCount : Nat
  forestryFireCount : Nat
  rateAdjustmentAssessors : Nat
  smallOwners : Nat
  largeOwners : Nat
  otherMembers : Nat
  committeeConsulted : Bool
  qualityOperability434Rules : Option Date
  countyGradedAccordingly : Option Date
  deriving Repr, ToJson, FromJson
def timberPanel (x : TimberClassification) :=
  x.boardAppointedStanding && x.boeCount==1 && x.forestryFireCount==1 && x.rateAdjustmentAssessors==5 &&
    x.smallOwners==1 && x.largeOwners==1 && x.otherMembers==0
def timberDefinitionRows (src : String) (x : TimberClassification) : Plan RegionalEffect :=
  if src == "431" then
    ⟨src,[regionalRow true "Definitions for timberland valuation.",
      regionalRow (x.eventualForestHarvest && !x.nurseryStock) "Timber, including Christmas trees on public or private land.",
      parcelTest x.chapter51100Zone,parcelTest (timberPanel x)]⟩
  else
    ⟨src,[dueOn true ⟨1977,3,1⟩ ++ parcelTest (timberPanel x && x.committeeConsulted &&
      x.qualityOperability434Rules.any (fun d => d.stamp≤19770301)),
      dueOn true ⟨1978,3,1⟩ ++ parcelTest (x.countyGradedAccordingly.any (fun d => d.stamp≤19780301)) ++
      regionalRow x.chapter51100Zone "County grade subject to regular assessment appeal."]⟩
inductive TimberArea where
  | delNorte | humboldt | sonoma | marin | monterey | santaCruz | sanMateo
  | mendocino (westAndSouthOfMainEel : Bool) | elsewhere
  deriving Repr, DecidableEq, ToJson, FromJson
structure TimberSite where
  area : TimberArea
  noOriginalRedwoodDetermined : Bool
  notCommerciallyReplantedRedwood : Bool
  zone51110Or51113 : Bool
  quality : Grade
  inoperable434 : Bool
  productiveHundredths : Nat
  existingCompatibleNonexclusive : Nat
  separateStructuresAndReasonableSite : Nat
  mineralResource : Bool
  deriving Repr, ToJson, FromJson
def redwoodRegion (x : TimberSite) := x.area != .elsewhere && x.area != .mendocino false
def whitewoodRegion (x : TimberSite) :=
  redwoodRegion x && (x.noOriginalRedwoodDetermined || x.notCommerciallyReplantedRedwood)
def forestZone (x : TimberSite) (y : Nat) : Region :=
  if !redwoodRegion x then .pineMixed else if y≥1985 && whitewoodRegion x then .whitewood else .redwood
def startingSchedule (x : TimberSite) (y : Nat) : Nat :=
  let (red,white,pine) := match (if x.inoperable434 then Grade.v else x.quality) with
    | .i => (180,130,98) | .ii => (150,95,69) | .iii => (130,80,56)
    | .iv => (114,60,39) | .v => (35,30,23)
  match forestZone x y with | .redwood => red | .whitewood => white | .pineMixed => pine
structure TimberVolume where
  fiscalStart : Nat
  total : Nat
  nonBoardFoot : Nat
  boardFootVolume : Nat
  deriving Repr, ToJson, FromJson
def periodHarvest (first : Nat) (values : List TimberVolume) : Option Rat := do
  let rates ← (List.range 5).mapM fun n => do
    let [v] := values.filter (fun a => a.fiscalStart==first+n) | none
    guard (v.total≥v.nonBoardFoot && v.boardFootVolume>0)
    return ((v.total-v.nonBoardFoot : Nat) : Rat)/v.boardFootVolume
  return rates.sum/5
structure TimberSchedule where
  site : TimberSite
  year : Nat
  previousAdjustedDollars : Option Nat
  harvest : List TimberVolume
  otherYearCertifiedDollars : Option Nat
  deriving Repr, ToJson, FromJson
def harvestRatio (x : TimberSchedule) : Option Nat := do
  guard (x.year≥1985)
  let newer ← periodHarvest (x.year-6) x.harvest
  let older ← periodHarvest (x.year-7) x.harvest
  guard (older>0)
  let k := 1000*newer/older
  return (2*k.num.natAbs+k.den)/(2*k.den)
def shiftedPerAcre (x : TimberSchedule) : Option Nat := do
  let k ← harvestRatio x
  let prior ← if x.year==1985 then some (startingSchedule x.site x.year) else x.previousAdjustedDollars
  return (prior*(1000+k)+1000)/2000
def siteRate (x : TimberSchedule) : Option Nat :=
  let s := x.site
  if !s.zone51110Or51113 || x.year<1984 then none
  else if x.year==1984 then some (startingSchedule s x.year)
  else if x.year==2025 then some (RestrictedLand.table (forestZone s x.year) s.quality s.inoperable434)
  else x.otherYearCertifiedDollars <|> shiftedPerAcre x
def timberUseCents (x : TimberSchedule) :=
  (siteRate x).map (fun amount => x.site.productiveHundredths*amount+x.site.existingCompatibleNonexclusive)
def siteValueRows (src : String) (x : TimberSchedule) : Plan RegionalEffect :=
  let s := x.site
  let y := x.year
  let active := s.zone51110Or51113 && y≥1984
  let annual := active && y≥1985
  let rate := siteRate x
  let reconstruction := shiftedPerAcre x
  let ratio := harvestRatio x
  let get := fun (amount : Option Nat) => regionalAmount (active && amount.isSome) (100*amount.getD 0)
  let amount := timberUseCents x
  let missing := seek (active && rate.isNone) "Obtain certified annual values or verify six years of statewide harvest and prior site value."
  let periodic := fun (n : Nat) =>
    let p := periodHarvest n x.harvest
    measured (annual && p.isSome) (p.getD 0)
  if src == "435" then
    ⟨src,[regionalAmount amount.isSome (amount.getD 0) ++ missing ++
        regionalRow active "Appeal value of existing compatible nonexclusive uses under regular procedure.",
      regionalRow (active && s.mineralResource) "May consider mines, minerals, geothermal resources, hydrocarbons and quarries.",
      regionalRow active "Structures and reasonable sites for approved compatible uses outside this article." ++
        regionalAmount active s.separateStructuresAndReasonableSite]⟩
  else
    ⟨src,[startsOn active (if y==1984 then ⟨1984,3,1⟩ else ⟨y,1,1⟩) ++ get rate ++ missing,
      regionalRow active "Initial site table in cents per acre." ++ regionalAmount active (100*startingSchedule s y),
      regionalRow true "Regions defined for timberland schedule.",parcelTest (redwoodRegion s),parcelTest (y≥1985 && whitewoodRegion s),
      parcelTest (!redwoodRegion s),regionalRow (active && s.inoperable434) "Use Site V.",
      regionalRow annual "Recalculate from overlapping five-fiscal-year harvest means.",
      periodic (y-6),periodic (y-7),exactPercent (annual && ratio.isSome) (((ratio.getD 0 : Rat)-1000)/10),
      get reconstruction ++ seek (annual && reconstruction.isSome && reconstruction != rate) "Verify reconstruction against certified table.",
      regionalRow (active && y≥1986) "Adjust prior adjusted value by half the rounded change.",
      dueOn annual ⟨y-1,11,30⟩,regionalRow true "Schedule reflects timber growing and constitutional policy."]⟩
def timberDebtRows (src : String) (q : Bool × Nat × Nat × Nat) : Plan RegionalEffect :=
  let (applies,total,revenue,bp) := q
  let useRate := applies && bp>0
  let equivalent := (revenue : Rat)*10000/bp
  ⟨src,[measured useRate (total+equivalent),measured useRate equivalent ++
    seek (applies && !useRate) "Obtain prior secured tax rate and certified Government Code 27423 amounts."]⟩
def timberStarts : TimberSchedule :=
  ⟨⟨.humboldt,false,false,true,.i,false,25000,480000,640000,true⟩,1985,none,
    (List.range 6).map (fun i => ⟨1978+i,if i==5 then 5000 else 10000,0,100⟩),none⟩
theorem harvest_change_halved :
    shiftedPerAcre timberStarts = some 171 ∧
    shiftedPerAcre {timberStarts with harvest := timberStarts.harvest.drop 1} = none ∧
    startingSchedule {timberStarts.site with area := .mendocino false, inoperable434 := true} 1985 = 23 := by decide +kernel
end TaxLaw.StateProcedureLaw
