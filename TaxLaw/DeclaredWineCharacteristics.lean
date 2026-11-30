import TaxLaw.MarketEntries
import TaxLaw.WineStatus

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for AlcoholLaw.Appraisal
structure WineReview where
  appraisal : AlcoholLaw.Appraisal
  ownCellarOrEligibleStateGroup : Bool := false
  post2004Imported : Bool := false
  certifiedWithAnalysis : Bool := false
  certifiedByPermittedWineryGroup : Bool := false
  agreementSatisfied : Bool := false
  concentrateAdded : Bool := false
  properKindVarietyQuantityAnd5511 : Bool := false
  sweetened : Bool := false
  spiritsAdded : Bool := false
  fermentedAlcoholBps : Nat := 0
  sugarUsed : Bool := false
  recognizedFoodSugar : Bool := false
  dextroseDryBps : Nat := 0
  liquid : Bool := false
  colorlessAndCompliantVolume : Bool := false
  pureSugarBps : Nat := 0
  originalAcidPpm : Nat := 0
  correctedAcidPpm : Nat := 0
  finalAcidPpm : Nat := 0
  correctingDeficiency : Bool := false
  brixBeforeHundredths : Nat := 0
  exclusiveHighAcidFruit : Bool := false
  additionsByVolumeBps : Nat := 0
  prohibitedColorHerbOrFlavor : Bool := false
  crossFruitBlend : Bool := false
  ordinaryNameKnown : Bool := false
  properOrdinaryName : Bool := false
  truthfulAdequateName : Bool := true
  distinguishesNonstandard : Bool := false
  designation : String := ""
  semiGenericByRegulation : Bool := false
  differentOrigin : Bool := false
  accompanyingTrueOrigin : Bool := false
  standardIdentity : Bool := false
  europeanCommunity : Bool := false
  foreignMarketOnly : Bool := false
  brand : Bool := false
  matchingPriorCertificate : Option California.Date := none
  deriving Repr, ToJson, FromJson
def pureSugar (x : WineReview) :=
  x.recognizedFoodSugar && x.dextroseDryBps ≥ 9500
def allowedSugar (x : WineReview) :=
  !x.sugarUsed || (pureSugar x && (!x.liquid || (x.colorlessAndCompliantVolume && x.pureSugarBps ≥ 6000)))
def concentrateMatches (x : WineReview) := x.ownCellarOrEligibleStateGroup && x.properKindVarietyQuantityAnd5511
def ameliorationLimit (x : WineReview) :=
  if !x.appraisal.eligibleGrape && x.exclusiveHighAcidFruit && x.originalAcidPpm ≥ 20000 then 6000 else 3500
def acidConditions (x : WineReview) :=
  x.ownCellarOrEligibleStateGroup && x.originalAcidPpm > 5000 && x.finalAcidPpm ≥ 5000 &&
    x.additionsByVolumeBps ≤ ameliorationLimit x &&
    (!x.spiritsAdded || x.fermentedAlcoholBps ≤ 1400) &&
    (x.appraisal.eligibleGrape || !x.correctingDeficiency ||
      (x.correctedAcidPpm > 5000 && x.brixBeforeHundredths ≤ 2500))
def regulatedStyle (x : WineReview) :=
  ["burgundy","claret","chablis","champagne","chianti","malaga","marsala","madeira","moselle",
   "port","rhine wine","hock","sauterne","haut sauterne","sherry","tokay"].contains x.designation.toLower
def reservedGeographicName (x : WineReview) := regulatedStyle x || x.designation.toLower == "retsina"
def labelGrandfathered (x : WineReview) :=
  x.matchingPriorCertificate.any (fun d => d.valid && d.stamp < 20060310)
structure WineAssessment where
  treatment : Bool
  additionsAllowed : Bool
  speciallySweetened : Bool
  heavyBlending : Bool
  standard : Bool
  semiGeneric : Bool
  specialLabelTest : Bool
  lawfulLabel : Bool
  deriving Repr, DecidableEq, ToJson
def appraiseWine (x : WineReview) : WineAssessment :=
  let p := x.appraisal
  let proof := x.certifiedWithAnalysis || x.agreementSatisfied || x.certifiedByPermittedWineryGroup
  let proper := (if x.post2004Imported then proof else p.cellarProper) &&
    (!x.concentrateAdded || concentrateMatches x)
  let sweet := if p.eligibleGrape then AlcoholLaw.sweetGrape p else AlcoholLaw.berry p
  let permitted := allowedSugar x && (!x.sweetened || sweet) && (!p.amelioratedByProducer || acidConditions x)
  let base := {p with cellarProper := proper && permitted}
  let special := AlcoholLaw.speciallySweet p && x.ownCellarOrEligibleStateGroup &&
    !x.crossFruitBlend && !x.spiritsAdded && allowedSugar x
  let agricultural := p.agriculturalNonFruitUnderRegulations && !x.spiritsAdded &&
    !x.prohibitedColorHerbOrFlavor && !x.crossFruitBlend
  let heavy := !x.sugarUsed && AlcoholLaw.natural {base with measuredSolidsBps := 0}
  let standard := AlcoholLaw.natural base || special || p.specialApprovedFormulaAndExclusiveQualifyingBase || agricultural
  let generic := regulatedStyle x || x.designation.toLower == "angelica" || x.semiGenericByRegulation
  let restricted := p.eligibleGrape && reservedGeographicName x &&
    p.alcoholBps ≥ 700 && p.alcoholBps ≤ 2400 && !x.foreignMarketOnly && x.brand
  let style := if restricted then
    x.standardIdentity && (x.europeanCommunity || (x.accompanyingTrueOrigin && labelGrandfathered x))
    else !(generic && x.differentOrigin) || (x.accompanyingTrueOrigin && x.standardIdentity)
  let truthful := AlcoholLaw.lawfulMark standard x.ordinaryNameKnown x.properOrdinaryName
    x.truthfulAdequateName x.distinguishesNonstandard
  ⟨proper,permitted,special,heavy,standard,generic,restricted,style && truthful⟩
def wineReviewResult (x : WineReview) : Option WineAssessment := do
  guard (x.matchingPriorCertificate.all California.Date.valid &&
    x.appraisal.alcoholBps ≤ 10000 && x.additionsByVolumeBps ≤ 10000)
  return appraiseWine x
def priorWineLabel : WineReview :=
  {appraisal := ⟨true,true,false,500,1200,true,true,false,false,false,false,false⟩,
   designation := "Chablis",differentOrigin := true,accompanyingTrueOrigin := true,standardIdentity := true,
   brand := true, matchingPriorCertificate := some ⟨2006,3,9⟩}
theorem cutover_requires_existing_label :
    (appraiseWine priorWineLabel).lawfulLabel &&
    !(appraiseWine {priorWineLabel with matchingPriorCertificate := some ⟨2006,3,10⟩}).lawfulLabel :=
  by decide +kernel

def naturalCellarRows (x : WineReview) : TradeRows :=
  let v := appraiseWine x
  let g := x.appraisal.eligibleGrape
  let lawful (b : Bool) := traceIf b "Statutory condition met"

  List.flatten
    [[[lawful v.treatment],
      [lawful v.treatment],
      [lawful x.agreementSatisfied],
      [lawful v.treatment],
      [lawful (x.post2004Imported && v.treatment)],
      [lawful x.certifiedWithAnalysis],
      [lawful x.agreementSatisfied],
      [lawful x.certifiedByPermittedWineryGroup],
      [lawful x.certifiedByPermittedWineryGroup]],
     List.replicate 3 [lawful x.appraisal.cellarProper],
     [[lawful (v.additionsAllowed && g)],
      [lawful (v.additionsAllowed && !g)]],
     List.replicate 4 [lawful x.appraisal.cellarProper],
     List.replicate 4 [lawful (x.concentrateAdded && v.treatment && concentrateMatches x)],
     [[checkIf v.treatment "Maximum amounts by regulation"]],
     List.replicate 3 [lawful (x.concentrateAdded && v.treatment && concentrateMatches x)]]

def grapeLimitsRows (x : WineReview) : TradeRows :=
  let v := appraiseWine x
  let g := x.appraisal.eligibleGrape
  let am := x.appraisal.amelioratedByProducer
  let lawful (b : Bool) := traceIf b "Statutory condition met"
  let sweet (b : Bool) := lawful (b && v.additionsAllowed)

  [[sweet (g && !am)],
   [sweet (g && am && acidConditions x)],
   [sweet (g && am)],
   [lawful (g && am && x.fermentedAlcoholBps≤1400)]]

def berryLimitsRows (x : WineReview) : TradeRows :=
  let v := appraiseWine x
  let g := x.appraisal.eligibleGrape
  let am := x.appraisal.amelioratedByProducer
  let lawful (b : Bool) := traceIf b "Statutory condition met"
  let sweet (b : Bool) := lawful (b && v.additionsAllowed)

  List.flatten
    [[[sweet (!g && !am)]],
     List.replicate 5 [sweet (!g && am)],
     [[countIf (!g && am) (ameliorationLimit x)]]]

def extraSweetRows (x : WineReview) : TradeRows :=
  let v := appraiseWine x
  let lawful (b : Bool) := traceIf b "Statutory condition met"

  [[lawful v.speciallySweetened],
   [lawful (v.speciallySweetened && !x.crossFruitBlend && !x.spiritsAdded)]]

def specialFormulaRows (x : WineReview) : TradeRows :=
  let v := appraiseWine x
  let lawful (b : Bool) := traceIf b "Statutory condition met"

  [[lawful x.appraisal.specialApprovedFormulaAndExclusiveQualifyingBase],
   [lawful (x.appraisal.specialApprovedFormulaAndExclusiveQualifyingBase && v.treatment)]]

def farmWineRows (x : WineReview) : TradeRows :=
  let ag := x.appraisal.agriculturalNonFruitUnderRegulations
  let lawful (b : Bool) := traceIf b "Statutory condition met"

  [[lawful ag],
   [traceIf (ag && (x.spiritsAdded || x.prohibitedColorHerbOrFlavor)) "Prohibited additives"],
   [traceIf (ag && x.crossFruitBlend) "Blending different agricultural commodities prohibited"]]

def geographicNameRows (x : WineReview) : TradeRows :=
  let v := appraiseWine x
  let g := x.appraisal.eligibleGrape
  let lawful (b : Bool) := traceIf b "Statutory condition met"
  let mark (b : Bool) := traceIf b (if v.lawfulLabel then "Label permitted" else "Label conditions unmet")

  List.flatten
    [[[mark v.standard],
      [mark (!v.standard)]],
     List.replicate 3 [mark (x.differentOrigin && v.semiGeneric && !v.specialLabelTest)],
     [[traceIf v.semiGeneric "Semi-generic designation"],
      [traceIf v.semiGeneric "Semi-generic designation"],
      [mark v.specialLabelTest],
      [mark v.specialLabelTest],
      [mark (v.specialLabelTest && x.europeanCommunity)],
      [mark (v.specialLabelTest && !x.europeanCommunity)],
      [lawful x.accompanyingTrueOrigin],
      [lawful x.standardIdentity],
      [lawful (labelGrandfathered x)],
      [mark (g && reservedGeographicName x)],
      [mark (!v.specialLabelTest)],
      [mark (x.appraisal.alcoholBps<700 || x.appraisal.alcoholBps>2400)],
      [mark x.foreignMarketOnly],
      [mark (!x.brand)]]]

def wineTerminologyRows (x : WineReview) : TradeRows :=
  let v := appraiseWine x
  let lawful (b : Bool) := traceIf b "Statutory condition met"

  [[lawful v.standard],
   [lawful v.heavyBlending],
   [lawful (pureSugar x)],
   [countIf true x.appraisal.measuredSolidsBps],
   [lawful (!x.crossFruitBlend)],
   [lawful x.ownCellarOrEligibleStateGroup],
   [lawful (x.liquid && allowedSugar x)]]

def wineCharacteristicsCalcRule (k : String) (x : WineReview) : Option (Resolution WineAssessment) := do
  guard (["US:5382","US:5383","US:5384","US:5385","US:5386","US:5387","US:5388","US:5392"].contains k)
  let r ← wineReviewResult x
  return .onlyWhen true r r

theorem wineCharacteristicsCalc_exact (k : String) (x : WineReview) (r : WineAssessment) :
    resolve (wineCharacteristicsCalcRule k) x = some r ↔ permits (wineCharacteristicsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive WineCharacteristicsQuestion where
  | naturalCellar (facts : WineReview)
  | grapeLimits (facts : WineReview)
  | berryLimits (facts : WineReview)
  | extraSweet (facts : WineReview)
  | specialFormula (facts : WineReview)
  | farmWine (facts : WineReview)
  | geographicName (facts : WineReview)
  | wineTerminology (facts : WineReview)
  deriving Repr, ToJson, FromJson

def wineCharacteristicsPlan : WineCharacteristicsQuestion → Plan TradeEffect
  | .naturalCellar x => ⟨"US:5382",naturalCellarRows x⟩
  | .grapeLimits x => ⟨"US:5383",grapeLimitsRows x⟩
  | .berryLimits x => ⟨"US:5384",berryLimitsRows x⟩
  | .extraSweet x => ⟨"US:5385",extraSweetRows x⟩
  | .specialFormula x => ⟨"US:5386",specialFormulaRows x⟩
  | .farmWine x => ⟨"US:5387",farmWineRows x⟩
  | .geographicName x => ⟨"US:5388",geographicNameRows x⟩
  | .wineTerminology x => ⟨"US:5392",wineTerminologyRows x⟩

abbrev wineCharacteristicsRule := readPlan wineCharacteristicsPlan
theorem wineCharacteristics_cases (k : String) (x : WineCharacteristicsQuestion) (v : Judgments TradeEffect) :
    resolve (wineCharacteristicsRule k) x = some v ↔ permits (wineCharacteristicsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
