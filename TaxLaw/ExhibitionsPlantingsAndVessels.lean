import TaxLaw.MarketEntries
import TaxLaw.PropertyClassesAndBases
import TaxLaw.MuseumAndVessel

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive DamagedPlanting where
  | none | freeze90 | freeze98 | freeze07 | winds07 | fires07
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ArtClass where
  | originalProduction | sculptureOrReplica | print | otherFineArt | restoredAircraft | donatedAircraft | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EffectCategory where
  | effect | furnishing | pet | vessel | aircraft | vehicle | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure OrchardSeason where
  plantedSeason : Nat := 0
  currentSeason : Nat := 0
  damageSeason : Nat := 0
  orchardFruitOrNut : Bool := false
  vineyardGrape : Bool := false
  severePruningToTrunkOrBud : Bool := false
  qualifyingDamageAndDeclaration : Bool := false
  cause : DamagedPlanting := .none
  deriving Repr, ToJson, FromJson

def plantingReset (x : OrchardSeason) :=
  let years := if x.vineyardGrape then 3 else 4
  let d := x.damageSeason
  x.severePruningToTrunkOrBud && x.qualifyingDamageAndDeclaration &&
    x.plantedSeason ≤ d && d ≤ x.plantedSeason+years && d ≤ x.currentSeason &&
    match x.cause with
    | .none => false
    | .freeze98 | .freeze07 => x.orchardFruitOrNut
    | _ => true

def plantingExempt (x : OrchardSeason) :=
  let s := if plantingReset x then x.damageSeason else x.plantedSeason
  x.orchardFruitOrNut != x.vineyardGrape && s ≤ x.currentSeason &&
    x.currentSeason ≤ s + (if x.vineyardGrape then 3 else 4)

structure ArtPiece where
  category : ArtClass := .other
  utilityIndustrialOrMechanicallyMade : Bool := false
  professionalSculptor : Bool := false
  qualifyingManualPrint : Bool := false
  boardAuthenticityRulesMet : Bool := false
  replicaSequenceZeroForOriginal : Nat := 0
  deriving Repr, ToJson, FromJson


def qualifyingArt (q : ArtPiece) :=
  !q.utilityIndustrialOrMechanicallyMade && match q.category with
  | .originalProduction => true
  | .sculptureOrReplica => q.professionalSculptor && q.replicaSequenceZeroForOriginal ≤ 10
  | .print => q.qualifyingManualPrint
  | .otherFineArt => q.boardAuthenticityRulesMet
  | _ => false

def qualifyingPlane (q : ArtPiece) := q.category == .restoredAircraft || q.category == .donatedAircraft

structure AircraftExhibit where
  individualNotForSale : Bool
  noncommercialNontransport : Bool
  poweredOriginalReplicaOrRestored : Bool
  age : Nat
  knownWorldwide : Nat
  days : CivicProperty.Availability
  affidavitAndAttendance : Bool
  initial : Bool
  deriving Repr, ToJson, FromJson

def vintagePlane (s : AircraftExhibit) :=
  CivicProperty.historicalAircraft (s.individualNotForSale,s.noncommercialNontransport,
    s.poweredOriginalReplicaOrRestored,s.age,s.knownWorldwide,s.days,s.affidavitAndAttendance,s.initial)
structure MooringClassification where
  stationaryDwelling : Bool := false
  noOwnPower : Bool := false
  continuousShoreUtilities : Bool := false
  permanentSewage : Bool := false
  isVessel : Bool := false
  periodReappraisalOrUnrebutted1979 : Bool := false
  escaped1979 : Bool := false
  roll1979Cents : Option Nat := none
  actual1979Cents : Option Nat := none
  determinedOn : Nat := 0
  deriving Repr, ToJson, FromJson

def floatingResidence (h : MooringClassification) :=
  h.stationaryDwelling && h.noOwnPower && h.continuousShoreUtilities && h.permanentSewage && !h.isVessel

/-- The old roll is applicable to a floating home that has not changed since
    the 1979 lien. A later change uses the ordinary §110.1 entry. -/
def mooredBase (m : MooringClassification) (record : AssessedPropertyRecord) : Option Nat := do
  guard (floatingResidence m && record.change.all (·.date > 19790301))
  let old := if m.escaped1979 then m.actual1979Cents
    else if m.periodReappraisalOrUnrebutted1979 || m.roll1979Cents == m.actual1979Cents then m.roll1979Cents
    else if m.determinedOn ≥ 19790301 && m.determinedOn ≤ 19830101 then m.actual1979Cents
    else none
  let value := classifyLevy {record with
    original := none, continuingBaseCents := record.continuingBaseCents.orElse (fun _ => old)}
  value.ordinarilyAssessedCents

structure MovableAssessmentFacts where
  fiscalStart : Nat := 2025
  item : EffectCategory := .other
  timberUnder436 : Bool := false
  exhibitImportedOnly : Bool := false
  removeAfterExhibit : Bool := false
  taxesElsewherePaid : Bool := false
  tradeOrBusiness : Bool := false
  investmentAnimal : Bool := false
  describedRegisteredTrailerOrDolly : Bool := false
  auxiliaryOrTow : Bool := false
  exclusivelyOffHighwayLoggingDolly : Bool := false
  computerEquipmentRelated : Bool := false
  sdscUcsdEquipment : Bool := false
  seaResearch : Bool := false
  harbor651Exception : Bool := false
  usedWithHigherValueShip : Bool := false
  onlyVesselSelected : Bool := false
  hullCents : Nat := 0
  motorEquipmentFurnishingCents : Nat := 0
  plant : Option OrchardSeason := none
  article : Option ArtPiece := none
  museum : Option CivicProperty.Museum := none
  antique : Option AircraftExhibit := none
  vessel : Option CivicProperty.Vessel := none
  craft : Option Parcel.Craft := none
  mooring : Option MooringClassification := none
  valuation : Option AssessedPropertyRecord := none
  deriving Repr, FromJson, ToJson

structure SpecialPropertyAssessment where
  resetSeason : Option Nat
  plantExempt : Bool
  timberExempt : Bool
  temporaryDisplay : Bool
  art : Option CivicProperty.Result
  aerospace : Option CivicProperty.Result
  historic : Option (CivicProperty.Result × Nat)
  household : Bool
  pet : Bool
  trailer : Bool
  computerExempt : Bool
  ship : Option CivicProperty.VesselAssessment
  documentedTaxableCents : Option Nat
  vessel228 : Bool
  vesselMarketCents : Nat
  smallBoatExempt : Bool
  floatingHome : Bool
  mooredBaseCents : Option Nat
  deriving Repr, DecidableEq, ToJson

def movableAssessment (x : MovableAssessmentFacts) : SpecialPropertyAssessment :=
  let exemptPet := x.item == .pet && !x.investmentAnimal && !x.tradeOrBusiness
  let art := x.article.any qualifyingArt
  let aircraft := x.fiscalStart ≥ 1979 && x.article.any qualifyingPlane
  let exposure (test : Bool) := x.museum.map fun z => if test then CivicProperty.exhibit z else .no
  let ship := x.vessel.bind fun z =>
    (CivicProperty.documented {z with documented := z.documented && x.craft.all Parcel.documented}).toOption
  let boat := x.craft.any Parcel.boat && !x.harbor651Exception
  let market := x.hullCents+x.motorEquipmentFurnishingCents
  let small := boat && market ≤ 40000 && !x.tradeOrBusiness && !x.usedWithHigherValueShip && x.onlyVesselSelected
  let floating := x.mooring.any floatingResidence && !x.craft.any Parcel.boat
  { resetSeason := (x.plant.filter plantingReset).map (·.damageSeason)
    plantExempt := x.plant.any plantingExempt
    timberExempt := x.timberUnder436
    temporaryDisplay := x.exhibitImportedOnly && x.removeAfterExhibit && x.taxesElsewherePaid
    art := exposure art
    aerospace := exposure aircraft
    historic := x.antique.map vintagePlane
    household := !x.tradeOrBusiness && (x.item == .effect || x.item == .furnishing || exemptPet)
    pet := exemptPet
    trailer := !x.exclusivelyOffHighwayLoggingDolly && (x.describedRegisteredTrailerOrDolly || x.auxiliaryOrTow)
    computerExempt := x.sdscUcsdEquipment && x.computerEquipmentRelated
    ship := ship
    documentedTaxableCents := ship.map fun z => (z.assessedTimes10000Cents+5000)/10000
    vessel228 := boat
    vesselMarketCents := market
    smallBoatExempt := small
    floatingHome := floating
    mooredBaseCents := (x.mooring.filter fun _ => floating).bind fun m => x.valuation.bind (mooredBase m) }

def applyMovableAssessment (x : MovableAssessmentFacts) := some (movableAssessment x)
def artLoan (casting : Nat) : MovableAssessmentFacts :=
  {museum := some (CivicProperty.loan 90 false), article := some ⟨.sculptureOrReplica,false,true,false,false,casting⟩}

def smallBoat (equipment : Nat) : MovableAssessmentFacts :=
  {craft := some ⟨true,false,false,false,true,false⟩, hullCents := 30000,
   motorEquipmentFurnishingCents := equipment, onlyVesselSelected := true, item := .vessel}

def anchoredHome (determination : Nat) : MovableAssessmentFacts :=
  {mooring := some {
     stationaryDwelling := true, noOwnPower := true, continuousShoreUtilities := true,
     permanentSewage := true, roll1979Cents := some 500000, actual1979Cents := some 600000, determinedOn := determination},
   valuation := some {}}

theorem tenth_replica_is_last :
    (movableAssessment (artLoan 10)).art = some .ordinary ∧
    (movableAssessment (artLoan 11)).art = some .no := by decide +kernel

theorem vessel_accessories_count :
    (movableAssessment (smallBoat 10000)).smallBoatExempt = true ∧
    (movableAssessment (smallBoat 10001)).smallBoatExempt = false ∧
    (movableAssessment {vessel := some (CivicProperty.vesselCase 150 false)}).documentedTaxableCents = some 400000 ∧
    (movableAssessment {vessel := some (CivicProperty.vesselCase 151 false)}).documentedTaxableCents = some 10000000 := by decide +kernel

theorem substitute_date_inclusive :
    (movableAssessment (anchoredHome 19830101)).mooredBaseCents = some 600000 ∧
    (movableAssessment (anchoredHome 19830102)).mooredBaseCents = none := by decide +kernel

def goodsRoll211Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let reset (c : DamagedPlanting) := num (v.resetSeason.filter fun _ => x.plant.any (·.cause == c))

  [[ok v.plantExempt],
   [reset .freeze90],
   [reset .freeze98, reset .freeze07],
   [reset .winds07],
   [reset .fires07],
   [ok v.timberExempt]]

def goodsRoll213Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.temporaryDisplay],
   [ok v.temporaryDisplay],
   [ok x.exhibitImportedOnly],
   [ok x.removeAfterExhibit],
   [ok x.taxesElsewherePaid]]

def goodsRoll217Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.art == some .ordinary), traceIf (v.art == some .discretionary) "Grant discretionary on certification"],
   [ok (x.article.any (fun z => qualifyingArt z))],
   [ok (x.article.any (fun z => z.category == .sculptureOrReplica && z.professionalSculptor))],
   [ok (x.article.any (fun z => z.category == .sculptureOrReplica && z.replicaSequenceZeroForOriginal ≤ 10))],
   [ok (x.article.any (fun z => z.utilityIndustrialOrMechanicallyMade))],
   [ok (x.article.any (fun z => z.category == .print && z.qualifyingManualPrint))],
   [ok (x.article.any (fun z => z.category == .otherFineArt && z.boardAuthenticityRulesMet))],
   [ok (x.museum.any (fun z => z.eligibleWorkOrAircraftAndClaim))],
   [ok (x.museum.isSome)],
   [ok (x.museum.any (fun z => z.loanBySellerPrimarilyHoldingForSale))],
   [ok (x.museum.any (fun z => CivicProperty.met 90 z.display))],
   [ok (x.museum.any (fun z => !CivicProperty.met 90 z.display && CivicProperty.possible 90 z.display))],
   [ok (x.museum.any (fun z => CivicProperty.openRegularly z.weeksAtLeast20HoursInPrevious12Months))],
   [ok (x.museum.any (fun z => !CivicProperty.sufficient z && CivicProperty.conditionalSite z))],
   [ok (v.art == some .cancelAndEscapePossible)]]

def goodsRoll224Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.household],
   [ok (x.tradeOrBusiness || x.item == .vessel || x.item == .aircraft || x.item == .vehicle)],
   [ok v.pet]]

def goodsRoll225Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.trailer],
   [ok x.exclusivelyOffHighwayLoggingDolly]]

def goodsRoll226Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.computerExempt],
   [ok v.computerExempt],
   [ok x.sdscUcsdEquipment],
   [ok x.computerEquipmentRelated]]

def goodsRoll227Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let under227 := v.ship.any (·.useQualifies)
  let harvestOrScience := under227 && x.vessel.any (·.eligibleExclusiveSeaHarvestOrResearch)

  [[fractionProjection v.ship (fun z => (z.taxableBP,10000)), centProjection v.documentedTaxableCents id],
   [ok (harvestOrScience && !x.seaResearch)],
   [ok (harvestOrScience && x.seaResearch)],
   [ok (x.vessel.any (fun z => under227 && CivicProperty.chartered z))]]

def goodsRoll228Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay v.smallBoatExempt v.vesselMarketCents],
   [ok v.vessel228],
   [pay v.vessel228 x.motorEquipmentFurnishingCents]]

def goodsRoll229Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.floatingHome],
   [centProjection v.mooredBaseCents (fun z => z)],
   [dateIf v.floatingHome ⟨1979,3,1⟩],
   [countIf v.floatingHome 1979],
   [dateIf v.floatingHome ⟨1983,1,1⟩],
   [ok v.floatingHome],
   [ok (x.mooring.any (fun z => z.stationaryDwelling))],
   [ok (x.mooring.any (fun z => z.noOwnPower))],
   [ok (x.mooring.any (fun z => z.continuousShoreUtilities))],
   [ok (x.mooring.any (fun z => z.permanentSewage))],
   [ok (x.mooring.any (fun z => z.isVessel || x.craft.any Parcel.boat))]]

def goodsRoll217_1Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.aerospace == some .ordinary), traceIf (v.aerospace == some .discretionary) "Grant discretionary on certification"],
   [ok (x.article.any (fun z => z.category == .restoredAircraft))],
   [ok (x.article.any (fun z => z.category == .donatedAircraft))],
   [ok (x.museum.any (fun z => z.eligibleWorkOrAircraftAndClaim))],
   [ok (x.museum.isSome && x.fiscalStart ≥ 1984)],
   [ok (x.museum.any (fun z => z.loanBySellerPrimarilyHoldingForSale))],
   [ok (x.museum.any (fun z => CivicProperty.met 90 z.display))],
   [ok (x.museum.any (fun z => !CivicProperty.met 90 z.display && CivicProperty.possible 90 z.display))],
   [ok (x.museum.any (fun z => CivicProperty.openRegularly z.weeksAtLeast20HoursInPrevious12Months))],
   [ok (x.museum.any (fun z => !CivicProperty.sufficient z && CivicProperty.conditionalSite z))],
   [ok (v.aerospace == some .cancelAndEscapePossible)],
   [ok (x.fiscalStart ≥ 1979)]]

def goodsRoll220_5Rows (x : MovableAssessmentFacts) : TradeRows :=
  let v := movableAssessment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.historic.any (fun z => z.1 == .ordinary))],
   [ok (v.historic.any (fun z => z.1 == .discretionary))],
   [ok (x.antique.any (fun z => z.individualNotForSale))],
   [ok (x.antique.any (fun z => z.noncommercialNontransport))],
   [ok (x.antique.any (fun z => CivicProperty.possible 12 z.days))],
   [ok (x.antique.any (fun z => z.affidavitAndAttendance))],
   [ok (x.antique.any (fun z => (z.poweredOriginalReplicaOrRestored && z.age ≥ 35) || z.knownWorldwide < 5))],
   [cashProjection v.historic (fun z => z.2)]]

def movablePropertyCalcRule (k : String) (x : MovableAssessmentFacts) : Option (Resolution SpecialPropertyAssessment) := do
  guard (["CA:211@RTC211.20083561","CA:213@RTC213.1939154","CA:217@RTC217.200522179","CA:224@RTC224.1974311","CA:225@RTC225.20018262","CA:226@RTC226.198815591","CA:227@RTC227.20006474","CA:228@RTC228.1983128111","CA:229@RTC229.1985146736","CA:217.1@RTC217.1.20042003","CA:220.5@RTC220.5.20042005"].contains k)
  let r ← applyMovableAssessment x
  return .onlyWhen true r r

theorem movablePropertyCalc_exact (k : String) (x : MovableAssessmentFacts) (r : SpecialPropertyAssessment) :
    resolve (movablePropertyCalcRule k) x = some r ↔ permits (movablePropertyCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MovablePropertyQuestion where
  | goodsRoll211 (facts : MovableAssessmentFacts)
  | goodsRoll213 (facts : MovableAssessmentFacts)
  | goodsRoll217 (facts : MovableAssessmentFacts)
  | goodsRoll224 (facts : MovableAssessmentFacts)
  | goodsRoll225 (facts : MovableAssessmentFacts)
  | goodsRoll226 (facts : MovableAssessmentFacts)
  | goodsRoll227 (facts : MovableAssessmentFacts)
  | goodsRoll228 (facts : MovableAssessmentFacts)
  | goodsRoll229 (facts : MovableAssessmentFacts)
  | goodsRoll217_1 (facts : MovableAssessmentFacts)
  | goodsRoll220_5 (facts : MovableAssessmentFacts)
  deriving Repr, ToJson, FromJson

def movablePropertyPlan : MovablePropertyQuestion → Plan TradeEffect
  | .goodsRoll211 x => ⟨"CA:211@RTC211.20083561",goodsRoll211Rows x⟩
  | .goodsRoll213 x => ⟨"CA:213@RTC213.1939154",goodsRoll213Rows x⟩
  | .goodsRoll217 x => ⟨"CA:217@RTC217.200522179",goodsRoll217Rows x⟩
  | .goodsRoll224 x => ⟨"CA:224@RTC224.1974311",goodsRoll224Rows x⟩
  | .goodsRoll225 x => ⟨"CA:225@RTC225.20018262",goodsRoll225Rows x⟩
  | .goodsRoll226 x => ⟨"CA:226@RTC226.198815591",goodsRoll226Rows x⟩
  | .goodsRoll227 x => ⟨"CA:227@RTC227.20006474",goodsRoll227Rows x⟩
  | .goodsRoll228 x => ⟨"CA:228@RTC228.1983128111",goodsRoll228Rows x⟩
  | .goodsRoll229 x => ⟨"CA:229@RTC229.1985146736",goodsRoll229Rows x⟩
  | .goodsRoll217_1 x => ⟨"CA:217.1@RTC217.1.20042003",goodsRoll217_1Rows x⟩
  | .goodsRoll220_5 x => ⟨"CA:220.5@RTC220.5.20042005",goodsRoll220_5Rows x⟩

abbrev movablePropertyRule := readPlan movablePropertyPlan
theorem movableProperty_cases (k : String) (x : MovablePropertyQuestion) (v : Judgments TradeEffect) :
    resolve (movablePropertyRule k) x = some v ↔ permits (movablePropertyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
