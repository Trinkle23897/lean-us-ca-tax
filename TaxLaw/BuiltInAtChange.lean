import TaxLaw.StockHistoryForLosses

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open EnterpriseLaw (MeasuringYear)

inductive AssetForLossTest where
  | included | excludedCash | excludedStableSecurity
  deriving Repr, ToJson, FromJson, DecidableEq
structure BeforeChangeAsset where
  category : AssetForLossTest
  market : Nat
  adjustedBasis : Nat
  deriving Repr, ToJson, FromJson
structure BuiltInPosition where
  assets : List BeforeChangeAsset := []
  accruedIncomeAdjustment : Nat := 0
  accruedDeductionAdjustment : Nat := 0
  -- §382(h)(8), debt, excluded assets and other adjustments made.
  acquiredValueInRelatedTwelveMonths : Markets.Fraction := ⟨0,1⟩
  adjustedGrossedUpPrice : Option Nat := none
  deriving Repr, ToJson, FromJson
def positionValue (x : BuiltInPosition) (category : AssetForLossTest) :=
  ((x.assets.filter (·.category == category)).map (·.market)).sum
def positionBasis (x : BuiltInPosition) :=
  ((x.assets.filter (·.category == .included)).map (·.adjustedBasis)).sum
def marketForBuiltIn (x : BuiltInPosition) (lossTest : Bool) :=
  let m := positionValue x .included
  if lossTest && Elections.eighty x.acquiredValueInRelatedTwelveMonths
    then min m (x.adjustedGrossedUpPrice.getD m) else m
def adjustedSpread (x : BuiltInPosition) (lossTest : Bool) : Int :=
  (marketForBuiltIn x lossTest : Int)-positionBasis x+x.accruedIncomeAdjustment-x.accruedDeductionAdjustment
def significantSpread (x : BuiltInPosition) (lossTest : Bool) :=
  Reorg.builtIn (marketForBuiltIn x lossTest) (adjustedSpread x lossTest)
def unrealizedGain (x : BuiltInPosition) := (significantSpread x false).toNat
def unrealizedLoss (x : BuiltInPosition) := (-(significantSpread x true)).toNat
def validBuiltIn (x : BuiltInPosition) :=
  x.acquiredValueInRelatedTwelveMonths.valid &&
    (!Elections.eighty x.acquiredValueInRelatedTwelveMonths || x.adjustedGrossedUpPrice.isSome) &&
    (unrealizedGain x == 0 || unrealizedLoss x == 0)

inductive RecognizedItem where
  | gain | election338 | loss | depreciationAmortizationDepletion | earlierIncome | earlierDeduction
  deriving Repr, ToJson, FromJson, DecidableEq
structure RecognizedAsset where
  kind : RecognizedItem
  date : Date
  amount : Nat
  -- 'none' means unproved. Supply holding immediately before a
  -- §382 change or on a §384 acquisition date, respectively.
  held : Option Bool := none
  marketAndBasis : Option (Nat × Nat) := none
  recoveryProvedUnrelated : Nat := 0
  deriving Repr, ToJson, FromJson

def shownGain (a : RecognizedAsset) := a.marketAndBasis.map (fun p => p.1-p.2)
def shownLoss (a : RecognizedAsset) := a.marketAndBasis.map (fun p => p.2-p.1)
def gainOnSale (a : RecognizedAsset) (restrict384 : Bool) :=
  if (if restrict384 then a.held == some false else a.held != some true) then 0
  else min a.amount ((shownGain a).getD (if restrict384 then a.amount else 0))
def lossOnSale (a : RecognizedAsset) :=
  if a.held == some false then 0 else min a.amount ((shownLoss a).getD a.amount)
def withinRecognition (d sale : Date) :=
  d.stamp ≤ sale.stamp && sale.stamp < (ISO.afterMonths d 60).stamp
def recognitionYear (d : Date) (y : MeasuringYear) :=
  d.stamp ≤ y.ends.stamp && y.begins.stamp < (ISO.afterMonths d 60).stamp

def currentBuiltIn (a : RecognizedAsset) (d : Date) (y : MeasuringYear) (for384 : Bool) : Nat :=
  if a.date.stamp < y.begins.stamp || y.ends.stamp < a.date.stamp then 0
  else if for384 && a.kind == .earlierIncome && recognitionYear d y then a.amount
  else if !withinRecognition d a.date then 0
  else match a.kind with
    | .gain | .election338 => gainOnSale a for384
    | .loss => lossOnSale a
    | .depreciationAmortizationDepletion => a.amount-a.recoveryProvedUnrelated
    | .earlierIncome | .earlierDeduction => a.amount

structure Recognitions where
  position : BuiltInPosition := {}
  events : List RecognizedAsset := []
  priorGains : Nat := 0
  priorLosses : Nat := 0
  prior384GainsOtherwiseOffset : Nat := 0
  election338Connected : Bool := false
  methodAndNonrecognitionAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson
def validRecognitions (r : Recognitions) :=
  r.methodAndNonrecognitionAdjustmentsVerified && validBuiltIn r.position &&
    r.events.all (fun a => a.date.valid && a.recoveryProvedUnrelated ≤ a.amount &&
      (r.election338Connected || a.kind != .election338))
def itemSum (r : Recognitions) (d : Date) (y : MeasuringYear) (for384 : Bool) (kind : RecognizedItem) :=
  ((r.events.filter (·.kind == kind)).map (fun a => currentBuiltIn a d y for384)).sum
def gainSum (r : Recognitions) (d : Date) (y : MeasuringYear) (for384 : Bool) :=
  let v := itemSum r d y for384
  v .gain+v .election338+v .earlierIncome
def lossSum (r : Recognitions) (d : Date) (y : MeasuringYear) :=
  let v := itemSum r d y false
  v .loss+v .depreciationAmortizationDepletion+v .earlierDeduction
def builtInIncrease (r : Recognitions) (d : Date) (y : MeasuringYear) (for384 : Bool) :=
  let prior := if for384 then r.prior384GainsOtherwiseOffset else r.priorGains
  min (unrealizedGain r.position-prior) (gainSum r d y for384)
def builtInRestriction (r : Recognitions) (d : Date) (y : MeasuringYear) :=
  min (unrealizedLoss r.position-r.priorLosses) (lossSum r d y)
def deemedPurchaseIncrease (r : Recognitions) (d : Date) (y : MeasuringYear) :=
  if r.election338Connected && unrealizedGain r.position == 0 then
    min (adjustedSpread r.position false).toNat (itemSum r d y false .election338) else 0

theorem contrary_burdens (a : RecognizedAsset) :
    gainOnSale a false ≤ gainOnSale a true ∧ gainOnSale a true ≤ a.amount ∧ lossOnSale a ≤ a.amount := by
  cases h : a.held with
  | none => simp [gainOnSale,lossOnSale,h,Nat.min_le_left]
  | some b => cases b <;> cases j : shownGain a <;> simp [gainOnSale,lossOnSale,h,j,Nat.min_le_left]
theorem purchase_cannot_add_twice (r : Recognitions) (d : Date) (y : MeasuringYear) :
    builtInIncrease r d y false = 0 ∨ deemedPurchaseIncrease r d y = 0 := by
  by_cases h : unrealizedGain r.position = 0
  · simp [builtInIncrease,h]
  · simp [deemedPurchaseIncrease,h]

def unsourcedRealization : RecognizedAsset := ⟨.gain,⟨2025,7,1⟩,60000,none,none,0⟩
def deemedPurchase (cost : Nat) : Recognitions :=
  {position := {assets := [⟨.included,1000000,cost⟩,⟨.excludedCash,500000,500000⟩]},
   events := [⟨.election338,⟨2025,6,30⟩,160000,some true,some (1000000,cost),0⟩],
   election338Connected := true,methodAndNonrecognitionAdjustmentsVerified := true}
theorem below_and_above_fifteen :
    let day := midyearStockWindow.day
    let year := EnterpriseLaw.calendar25
    builtInIncrease (deemedPurchase 850000) day year false = 0 ∧
    deemedPurchaseIncrease (deemedPurchase 850000) day year = 150000 ∧
    builtInIncrease (deemedPurchase 849999) day year false = 150001 ∧
    deemedPurchaseIncrease (deemedPurchase 849999) day year = 0 ∧
    gainOnSale unsourcedRealization false = 0 ∧ gainOnSale unsourcedRealization true = 60000 ∧
    lossOnSale {unsourcedRealization with kind := .loss} = 60000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
