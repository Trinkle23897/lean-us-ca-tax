import TaxLaw.AirlinerCostHistory
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive JetType where
  | mainline | regional | productionCargo | convertedCargo
  deriving Repr, DecidableEq, ToJson, FromJson
structure AirlineIndicator where
  operatingRevenuePerMile : Nat
  costPerAvailableMile : Nat
  actualLoad : Nat
  breakEvenLoad : Nat
  yieldPerPassengerMile : Nat
  deriving Repr, ToJson, FromJson
def netMile (x : AirlineIndicator) := (x.operatingRevenuePerMile : Int)-x.costPerAvailableMile
def loadFactor (cargo : Bool) (x : AirlineIndicator) :=
  (x.actualLoad : Int)-(if cargo then 0 else x.breakEvenLoad)
structure IndustryStudy where
  priorCalendar : AirlineIndicator
  tenBefore : List AirlineIndicator
  deriving Repr, ToJson, FromJson
def industryDecrease (x : IndustryStudy) (indicator : AirlineIndicator → Int) : Option Rat := do
  let sum := (x.tenBefore.map indicator).sum
  guard (x.tenBefore.length == 10 && sum>0)
  return 1 - (10 : Rat)*(indicator x.priorCalendar)/sum
def industryAdjustment (cargo : Bool) (x : IndustryStudy) : Option Rat := do
  let revenue ← industryDecrease x netMile
  let load ← industryDecrease x (loadFactor cargo)
  if cargo then return (revenue+load)/2
  let yield ← industryDecrease x (fun r => r.yieldPerPassengerMile)
  return (35*revenue + 35*load + 30*yield)/100
def economicLoss (decline : Rat) := if decline>1/10 then decline else 0
structure JetImprovement where
  cents : Nat
  materialValueAdded : Bool
  substantiallyProlongsLife : Bool
  newUse : Bool
  heavyVisit : Bool
  routine : Bool
  deriving Repr, ToJson, FromJson
def jetImprovements (x : List JetImprovement) :=
  let qualified := x.filter fun p =>
    !p.routine && (p.materialValueAdded || p.substantiallyProlongsLife || (p.newUse && !p.heavyVisit))
  (qualified.map JetImprovement.cents).sum
structure CarrierJet where
  basis : AirlinerBasis
  assignmentNotSaleLeaseback : Bool
  improvementsNotYetCounted : List JetImprovement
  originalOwnerManufacturerCost : Option Nat
  usedWinterWholesale : Option Nat
  twoYearWinterWholesale : Option Nat
  ageMonths : Nat
  conversionCost : Nat
  indexAtConversion : Nat
  monthsAfterConversion : Nat
  passengerCostTrendedBeforeConversion : Nat
  deriving Repr, ToJson, FromJson
def preConversionBasis (p : CarrierJet) :=
  let a := originalBeforeTransaction p.basis.acquired
  let transaction := p.basis.transactionFederalBurdensTransferred.getD a
  if p.assignmentNotSaleLeaseback && (predecessorBasis p.basis).isNone then ((a : Rat)+transaction)/2
  else airlinerCost true p.basis
def guideMethod (p : CarrierJet) : Option Rat := do
  if let some quote := p.usedWinterWholesale then return (quote : Rat)*9/10
  guard (p.ageMonths<24)
  let older ← p.twoYearWinterWholesale
  let cost := preConversionBasis p
  let drop := max 0 (cost-(older : Rat)*9/10)
  return cost-min (cost/20) (drop/2)
def newCostAndImprovements (p : CarrierJet) :=
  p.basis.uncountedAdditions + jetImprovements p.improvementsNotYetCounted
def jetTrend (regional : Bool) (p : CarrierJet) : Option Rat := do
  let x := p.basis
  guard (x.indexAtLien>0 && acquisitionIndex x>0)
  let factor := (x.indexAtLien : Rat)/acquisitionIndex x *
    straightGood (if regional then 16 else 20) x.monthsFromDeliveryToOwnerOrOperator
  return (preConversionBasis p + newCostAndImprovements p)*max (1/4 : Rat) factor
def convertedAddition (p : CarrierJet) :=
  (p.conversionCost : Rat)*(if p.ageMonths<180 then 3/4 else 1/2)
def usedPassengerValue (p : CarrierJet) :=
  p.usedWinterWholesale.any (fun q => q≤p.passengerCostTrendedBeforeConversion)
def convertedParts (p : CarrierJet) : Option (Rat × Rat) := do
  let quote ← p.usedWinterWholesale
  guard (p.indexAtConversion>0 && p.basis.indexAtLien>0)
  let original := (9 : Rat)*min p.passengerCostTrendedBeforeConversion quote/10
  let additions := convertedAddition p + newCostAndImprovements p
  let trend := (p.basis.indexAtLien : Rat)/p.indexAtConversion*max (15/100 : Rat) (straightGood 16 p.monthsAfterConversion)
  if usedPassengerValue p then return (original,additions*trend)
  return (0,(original+additions)*trend)
def convertedValue (loss : Rat) (jet : CarrierJet) : Option Rat := do
  let (fixed,subject) ← convertedParts jet
  return fixed+subject*(1-loss)
def originalOwnerCap (fiscalYear : Nat) (p : CarrierJet) (amount : Rat) :=
  if fiscalYear<2011 then amount else
    match p.originalOwnerManufacturerCost with
    | some cost => min amount (cost : Rat)
    | none => amount
def fleetTotals (year : Nat) (route : JetType) (loss : Rat) (jets : List CarrierJet) : Option (Rat × Rat) := do
  guard (!jets.isEmpty && loss≤1)
  let costs ← jets.mapM fun p => do
    if route == .convertedCargo then convertedValue loss p else
      let trended ← jetTrend (route == .regional) p
      return originalOwnerCap year p (trended*(1-loss))
  if route == .convertedCargo then return (costs.sum,costs.sum)
  let guides ← jets.mapM fun p => (guideMethod p).map (originalOwnerCap year p)
  return (costs.sum,guides.sum)

def periodJet : CarrierJet :=
  ⟨airlinerExample,false,[⟨4500000,true,false,false,true,false⟩],some 100000000,some 92000000,
    none,180,20000000,104,40,120000000⟩
theorem jet_method_boundaries :
    convertedAddition periodJet = 10000000 ∧
    convertedAddition {periodJet with ageMonths := 179} = 15000000 ∧
    economicLoss (10/100) = 0 ∧
    economicLoss (11/100) = 11/100 ∧
    originalOwnerCap 2010 periodJet 115000000 = 115000000 ∧
    originalOwnerCap 2011 periodJet 115000000 = 100000000 := by decide +kernel
end TaxLaw.StateProcedureLaw
