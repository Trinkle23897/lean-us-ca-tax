import TaxLaw.AirportAllocationRegimes
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive AcquiredAircraft where
  | gaapNet (acquisition excludedTransport excludedInterest excludedPriorImprovements : Nat)
  | leasedCostUnavailable (averageNewPrice : Nat)
  | leasedNoNewQuote (indicator conversions excludedImprovements : Nat)
  deriving Repr, ToJson, FromJson
def originalBeforeTransaction : AcquiredAircraft → Nat
  | .gaapNet a t i p => a+t+i+p
  | .leasedCostUnavailable n => n
  | .leasedNoNewQuote n c i => n+c+i
structure AirlinerBasis where
  acquired : AcquiredAircraft
  transactionFederalBurdensTransferred : Option Nat
  predecessorReportOnMergerBankruptcyOrMethodChange : Option Nat
  costPresumptionRebutted : Bool
  uncountedAdditions : Nat
  indexAtAcquisition : Nat
  indexAtManufacture : Nat
  indexAtLien : Nat
  monthsFromDeliveryToOwnerOrOperator : Nat
  deriving Repr, ToJson, FromJson
def predecessorBasis (x : AirlinerBasis) :=
  if x.costPresumptionRebutted then none else x.predecessorReportOnMergerBankruptcyOrMethodChange
def guideAcquisition (x : AirlinerBasis) :=
  (predecessorBasis x).isNone && (match x.acquired with | .leasedCostUnavailable _ => true | _ => false)
def acquisitionIndex (x : AirlinerBasis) :=
  if guideAcquisition x then x.indexAtManufacture else x.indexAtAcquisition
def transactionBasis (half : Bool) (x : AirlinerBasis) : Rat :=
  let original := originalBeforeTransaction x.acquired
  let above := x.transactionFederalBurdensTransferred.getD 0 - original
  (original : Rat) + (above : Rat) / (if half then 2 else 1)
def airlinerCost (half : Bool) (x : AirlinerBasis) : Rat :=
  ((predecessorBasis x).map (fun (n : Nat) => (n : Rat))).getD (transactionBasis half x)
def straightGood (life months : Nat) := ((12*life-months : Nat) : Rat) / (12*life)
def trendedAirliner (life : Nat) (half : Bool) (x : AirlinerBasis) :=
  let trend := (x.indexAtLien : Rat)/acquisitionIndex x
  (airlinerCost half x + x.uncountedAdditions) * max (1/4 : Rat) (trend * straightGood life x.monthsFromDeliveryToOwnerOrOperator)
def usedPriceMean (years : Nat) (quotes : List (List Nat)) : Option Rat :=
  let prices := (quotes.take years).flatten
  if prices.isEmpty then none else some ((prices.sum : Rat)/prices.length)
structure OlderAircraft where
  year : Nat
  certificated : Bool
  escapeUnder531Series : Option Date
  timelyEscape : Bool
  countyOffers5096_3 : Bool
  enrolled : Nat
  basis : AirlinerBasis
  yearsSeriesInRevenueService : Nat
  oldestYearsUsedPrices : List (List Nat)
  useMinimum : Option Nat
  historicAssociationMinimum : Option Nat
  historicalMarketMethod : Option Nat
  discontinuedAssociation1998Market : Option Nat
  marketEvidenceLoss : Option Nat
  allowedLoss : Nat
  guideDiscontinuedOrChanged : Bool
  agreedSubstitution : Bool
  informationAvailable : Bool
  reportedCostAndAdditions : Bool
  deriving Repr, ToJson, FromJson
def historicAssociation (p : OlderAircraft) := p.year≤1997 && p.countyOffers5096_3
def aircraftMarketOnly (p : OlderAircraft) :=
  if historicAssociation p then p.historicalMarketMethod else p.discontinuedAssociation1998Market
def aircraftMinimum (p : OlderAircraft) : Option Rat :=
  if historicAssociation p then p.historicAssociationMinimum.map (fun (n : Nat) => (n : Rat))
  else if p.yearsSeriesInRevenueService≥8 then usedPriceMean 1 p.oldestYearsUsedPrices else none
def olderAircraftValue (p : OlderAircraft) : Option Rat := do
  guard (!p.guideDiscontinuedOrChanged || p.agreedSubstitution)
  if let some market := aircraftMarketOnly p then
    if historicAssociation p then return market
    let used ← usedPriceMean 5 p.oldestYearsUsedPrices
    return min (market : Rat) used
  guard (acquisitionIndex p.basis > 0 && p.basis.indexAtLien>0)
  let cost := trendedAirliner 16 (p.year == 2003) p.basis
  if let some chosen := p.useMinimum then
    let maximum ← aircraftMinimum p
    guard ((chosen : Rat)≤maximum)
    return max (chosen : Rat) cost
  return cost
def olderMethodRows (current enabled : Bool) (x : OlderAircraft) : List (List (Norm RegionalEffect)) :=
  let result := olderAircraftValue x
  let value := result.getD 0
  let use := enabled && result.isSome
  let cost := use && (aircraftMarketOnly x).isNone
  let market := use && (aircraftMarketOnly x).isSome
  let evidence := (x.marketEvidenceLoss.getD 0 : Nat)
  let loss := use && 10*(evidence : Rat)>value
  let permitted := x.allowedLoss == 0 || (loss && x.allowedLoss≤evidence && (x.allowedLoss : Rat)≤value)
  let price := value-x.allowedLoss
  let b := x.basis
  [seek (enabled && (!use || !permitted)) "Verify cost, guides, elected minimum and supported adjustment." ++
     regionalRow (use && permitted && price == (x.enrolled : Rat)) "Presumed full market value." ++ measured (use && permitted) price,
   measured cost (airlinerCost current b),regionalAmount cost (originalBeforeTransaction b.acquired),
   measured (cost && b.transactionFederalBurdensTransferred.isSome) (transactionBasis current b),
   regionalRow (cost && (predecessorBasis b).isSome) "Prior reported cost and acquisition date presumed." ++
     regionalRow (cost && guideAcquisition b) "Use average new price and manufacture date.",
   measured cost (trendedAirliner 16 current b),
   measured (cost && (aircraftMinimum x).isSome) ((aircraftMinimum x).getD 0),
   measured market value,regionalAmount market ((aircraftMarketOnly x).getD 0),
   measured (market && !historicAssociation x) ((usedPriceMean 5 x.oldestYearsUsedPrices).getD 0),
   regionalRow loss "Market-supported extraordinary obsolescence may be allowed. Failure to allow may be challenged.",
   regionalRow (enabled && x.guideDiscontinuedOrChanged) "Substitute guide or adjustment agreed by airlines and taxing counties."]
def oldAircraftRows (src : String) (p : OlderAircraft) : Plan RegionalEffect :=
  let past := p.year≤1997
  let early := past && p.certificated && p.countyOffers5096_3
  let escape := p.timelyEscape && p.escapeUnder531Series.any (fun d => d.stamp≥19980401)
  let covered := p.certificated && (p.escapeUnder531Series.isNone || escape)
  let first := covered && p.year≤2002 && (!past || escape)
  let latter := covered && p.year == 2003
  let follows := (olderAircraftValue p).any (fun v => (p.enrolled : Rat) == v-p.allowedLoss &&
    (p.allowedLoss == 0 || (p.allowedLoss≤p.marketEvidenceLoss.getD 0 && (10 : Rat)*(p.marketEvidenceLoss.getD 0 : Nat)>v)))
  let report := (first || latter) && p.informationAvailable
  ⟨src,[regionalAmount (early && (p.escapeUnder531Series.isNone || (escape && follows))) p.enrolled ++
    regionalRow early "Existing nonescape values stand. Audit offsets, reporting corrections and allocation presumptions survive." ++
    regionalRow (early && escape) "Use applicable year's association methods, market and minimum values."] ++
    olderMethodRows false first p ++ olderMethodRows true latter p ++
    [regionalRow report "Report available original cost and additions annually." ++
      regionalRow (report && !p.reportedCostAndAdditions) "Assessor may make 501 assessment."]⟩
def airlinerExample : AirlinerBasis :=
  ⟨.gaapNet 98400000 1000000 600000 0,some 140000000,none,false,0,100,95,125,96⟩
def olderIllustration : OlderAircraft :=
  ⟨2003,true,none,false,true,75000000,airlinerExample,9,[[68000000,69500000]],none,none,none,none,
    some 7500000,0,false,false,true,true⟩
theorem cost_increment_halved_in_2003 :
    olderAircraftValue {olderIllustration with year := 2002} = some 87500000 ∧
    olderAircraftValue olderIllustration = some 75000000 ∧
    olderAircraftValue {olderIllustration with yearsSeriesInRevenueService := 7, useMinimum := some 65000000} = none :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
