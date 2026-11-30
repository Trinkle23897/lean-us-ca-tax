import TaxLaw.CommercialJetMethods
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

structure AirframeSeries where
  certifiedCaliforniaSitus : Bool
  year : Nat
  manufacturer : String
  configurableAbout100Plus : Bool
  usualSeats : Nat
  convertedFromPassengerToCargo : Bool
  cargoSinceManufacture : Bool
  electedClass : JetType
  models : List CarrierJet
  dot : IndustryStudy
  rebuttedByEvidence : Bool
  guideDiscontinuedOrChanged : Bool
  replacementAgreed : Bool
  boardSelectedGuide : Bool
  costsAvailable : Bool
  costsReported : Bool
  deriving Repr, ToJson, FromJson
def mainlineMaker (s : String) := ["Boeing","Airbus","McDonnell Douglas"].contains s
def regionalMaker (s : String) :=
  ["ATR","Beech","British Aerospace Jetstream","Canadair Regional Jet","Cessna","DeHaviland","Embraer","Fairchild","Saab"].contains s
def jetMatches (p : AirframeSeries) :=
  if p.convertedFromPassengerToCargo then p.electedClass == .convertedCargo
  else if p.cargoSinceManufacture then p.electedClass == .productionCargo
  else match p.electedClass with
    | .mainline => mainlineMaker p.manufacturer || p.configurableAbout100Plus
    | .regional => regionalMaker p.manufacturer || p.usualSeats<100
    | _ => false
def cargoSeries (p : AirframeSeries) := p.electedClass == .productionCargo || p.electedClass == .convertedCargo
def seriesEstimates (p : AirframeSeries) : Option (Rat × Rat) := do
  guard (p.year≥2005 && p.year≤2016 && p.certifiedCaliforniaSitus && jetMatches p &&
    (!p.guideDiscontinuedOrChanged || p.replacementAgreed || p.boardSelectedGuide))
  let change ← industryAdjustment (cargoSeries p) p.dot
  fleetTotals p.year p.electedClass (economicLoss change) p.models
def seriesRows (src : String) (p : AirframeSeries) : Plan RegionalEffect :=
  let eligible := p.certifiedCaliforniaSitus && p.year≥2005 && p.year≤2016
  let result := seriesEstimates p
  let ok := result.isSome
  let totals := result.getD (0,0)
  let conv := ok && p.electedClass == .convertedCargo
  let ordinary := ok && !conv
  let cargo := ok && cargoSeries p
  let passenger := ok && !cargo
  let regional := p.electedClass == .regional
  let active := fun (onlyConverted : Bool) => if onlyConverted then conv else ordinary
  let presumed := fun (b : Bool) =>
    regionalRow (active b && p.year≥2011) "Presumption rebuttable by appraisal, invoice, expert testimony or other evidence." ++
    measured (active b && !p.rebuttedByEvidence) (min totals.1 totals.2)
  let raw := (industryAdjustment (cargoSeries p) p.dot).getD 0
  let change := fun b => exactPercent b (100*raw)
  let allowance := fun b => exactPercent b (100*economicLoss raw)
  let any := fun (b : Bool) (test : CarrierJet → Bool) => b && p.models.any test
  let guide := any conv usedPassengerValue
  let trended := any conv (fun x => !usedPassengerValue x)
  let base := eligible && p.costsAvailable
  let use := regionalRow eligible
  ⟨src,[
    presumed false ++ seek (eligible && !ok) "Verify classification, original costs, indices, improvements, price guide and ten positive benchmark averages.",
    measured ordinary totals.1,
    regionalRow ordinary "Use GAAP acquisition plus omitted costs or leased-aircraft fallback." ++
      p.models.flatMap (fun x => measured ordinary (preConversionBasis x)),
    regionalRow (any ordinary (fun p => p.basis.transactionFederalBurdensTransferred.isSome))
      "Average qualified transaction and taxpayer cost, subject to sale/leaseback floor.",
    regionalRow (any ordinary (fun p => (predecessorBasis p.basis).isSome)) "Use predecessor cost and acquisition date subject to rebuttal.",
    regionalRow (ordinary && !regional) "Monthly aircraft PPI and 20-year percent-good with 25 percent combined floor.",
    regionalRow (ordinary && regional) "Monthly aircraft PPI and 16-year percent-good with 25 percent combined floor.",
    regionalRow (any ordinary (fun p => guideAcquisition p.basis)) "Average new guide price uses manufacture date.",
    regionalRow passenger "Test passenger economic obsolescence.",
    regionalRow passenger "Prior calendar DOT System Pax. Majors.",parcelTest (passenger && p.dot.tenBefore.length == 10),
    change passenger,exactPercent passenger 35,exactPercent passenger 35,exactPercent passenger 30,allowance passenger,
    regionalRow cargo "Test production freighter obsolescence.",
    regionalRow cargo "Prior calendar DOT System Cargo Majors.",parcelTest (cargo && p.dot.tenBefore.length == 10),
    change cargo,allowance cargo,
    measured ordinary totals.2,
    regionalRow (any ordinary (fun p => p.usedWinterWholesale.isNone && p.ageMonths<24))
      "Use half decline to discounted two-year price, at most 5 percent of original cost.",
    presumed true,
    regionalRow conv "Start with lesser passenger basis.",
    regionalRow trended "Trended passenger cost less 10 percent tear-outs.",
    regionalRow guide "Winter passenger wholesale price less 10 percent tear-outs.",
    regionalRow conv "Add adjusted conversion cost.",
    exactPercent (any conv (fun p => p.ageMonths≥180)) 50, exactPercent (any conv (fun p => p.ageMonths<180)) 75,
    regionalRow conv "Add unincluded improvements and capitalized interest at full cost.",
    regionalRow trended "Trend from conversion with 16-year table and 15 percent good floor.",
    regionalRow guide "Trend improvements and conversion only with 16-year table and 15 percent good floor.",
    allowance trended,regionalRow guide "Reduce improvements and adjusted conversion only." ++ allowance guide,
    regionalRow (eligible && p.guideDiscontinuedOrChanged)
      (if p.replacementAgreed then "Use agreed substitute." else "BOE determines substitute."),
    regionalRow base "Annual property statement must disclose available original cost and improvements." ++
      regionalRow (base && !p.costsReported) "Assessor may assess under 501.",
    parcelTest (eligible && jetMatches p),parcelTest (eligible && p.convertedFromPassengerToCargo),
    parcelTest (eligible && (mainlineMaker p.manufacturer || p.configurableAbout100Plus)),
    parcelTest (eligible && mainlineMaker p.manufacturer),parcelTest (eligible && p.configurableAbout100Plus),
    parcelTest (eligible && p.cargoSinceManufacture),parcelTest (eligible && (regionalMaker p.manufacturer || p.usualSeats<100)),
    parcelTest (eligible && regionalMaker p.manufacturer),parcelTest (eligible && p.usualSeats<100),
    regionalAmount eligible (p.models.map newCostAndImprovements).sum,
    use "Net seat-mile revenue deducts available seat-mile costs.",use "Net passenger load deducts break-even load.",
    use "Net ton-mile revenue deducts available ton-mile costs.",use "Yield measures revenue per revenue passenger mile.",
    use "Ton load measures effective cargo capacity use.",
    regionalRow (eligible && p.year≥2011) "2011 amendments apply. Cap individual original-owner aircraft under subdivision (a) at manufacturer cost."]⟩
def passengerSeries : AirframeSeries :=
  ⟨true,2015,"Boeing",true,140,false,false,.mainline,[periodJet],
    ⟨⟨140,100,88,80,230⟩,List.replicate 10 ⟨150,100,89,80,250⟩⟩,false,false,false,false,true,true⟩
theorem yearly_jet_limit :
    (seriesEstimates passengerSeries).isSome = true ∧
    seriesEstimates {passengerSeries with year := 2017} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
