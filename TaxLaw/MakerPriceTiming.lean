import TaxLaw.MarketEntries
import TaxLaw.ManufacturerSaleRelief

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Monetary inputs and results are cents. Reference prices, including deemed
    values and any contract rights, are net of specifically permitted adjustments. -/
structure ProducerPrice where
  invoice : Nat
  extraPacking : Nat := 0
  exciseAndEstablishedExclusions : Nat := 0
  includedLocalAd : Nat := 0
  qualifyingSeparateRefundableAd : Bool := false
  calendarYTDAdCapacityBeforeCharge : Nat := 0
  inTimeAdReimbursement : Nat := 0
  reachedFollowingMay : Bool := false
  retail : Bool := false
  toRetailer : Bool := false
  consignment : Bool := false
  nonArmBelowFair : Bool := false
  armsLength : Bool := true
  regularBothChannelsNoTaxBenefit : Bool := false
  highestOwnWholesale : Nat := 0
  highestMarketWholesale : Nat := 0
  ordinaryManufacturerPrice : Nat := 0
  affiliatedIndependentRetailersOnlyLowest? : Option Nat := none
  exclusiveRelatedChain : Bool := false
  affiliateRetailerPrice : Nat := 0
  comparableToDistributor : Nat := 0
  comparableToRetailer : Nat := 0
  deriving Repr, ToJson, FromJson

def nearestPrice (n d : Nat) := (n+d/2)/d
def rawMakerPrice (p : ProducerPrice) :=
  p.invoice+p.extraPacking-p.exciseAndEstablishedExclusions
def excludedAdCharge (p : ProducerPrice) :=
  if !p.qualifyingSeparateRefundableAd then 0 else
  let maxCharge := min (min p.includedLocalAd ((rawMakerPrice p-p.includedLocalAd)/20))
    p.calendarYTDAdCapacityBeforeCharge
  if p.reachedFollowingMay then min maxCharge p.inTimeAdReimbursement else maxCharge
def actualMakerPrice (p : ProducerPrice) := rawMakerPrice p - excludedAdCharge p
def constructiveCase (p : ProducerPrice) := p.retail || p.consignment || p.nonArmBelowFair
def specialRetailer (p : ProducerPrice) :=
  (p.retail || p.toRetailer) && p.armsLength && p.regularBothChannelsNoTaxBenefit
def independentPrice (p : ProducerPrice) :=
  p.affiliatedIndependentRetailersOnlyLowest?.map fun v => nearestPrice (9*v) 10
def exclusivePrice (p : ProducerPrice) :=
  nearestPrice (p.affiliateRetailerPrice*p.comparableToDistributor) p.comparableToRetailer
def taxableMakerPrice (p : ProducerPrice) :=
  let actual := actualMakerPrice p
  if specialRetailer p then min actual p.highestOwnWholesale
  else if !constructiveCase p then actual
  else if p.exclusiveRelatedChain then
    min (exclusivePrice p) ((independentPrice p).getD (exclusivePrice p))
  else (independentPrice p).getD
    (if p.retail then min actual p.highestMarketWholesale else p.ordinaryManufacturerPrice)

inductive MakerAction where
  | sale | installment | conditionalSale | chattel | transferredAccount
  | lease | saleAfterLease | leaseCanceled | used
  deriving Repr, DecidableEq, ToJson, FromJson
structure MakerEvent where
  price : ProducerPrice
  event : MakerAction
  levy : Nat
  currentDueBps : Nat
  fixedTaxCents? : Option Nat := none
  payment : Nat := 0
  ifAllInstallmentsPaidTax : Nat := 0
  insolvencySaleAllocatedCap? : Option Nat := none
  alreadyPaid : Nat := 0
  sameItemArmSalesAtQualifyingLease : Bool := false
  firstCoveredIsInitialLease : Bool := true
  atFirstCoveredConstructive : Nat := 0
  atFirstCoveredFmv : Nat := 0
  firstCoveredBps : Nat := 0
  carFirstLease : Bool := true
  totalCarLeasePrice : Nat := 0
  componentOfOwnTaxableArticle : Bool := false
  nonfuelGasolineMaterial : Bool := false
  elected4223Price? : Option Nat := none
  deriving Repr, ToJson, FromJson

def taxOnPrice (amount rate : Nat) := nearestPrice (amount*rate) 10000
def makerSelfUse (x : MakerEvent) :=
  x.event == .used &&
    ([4071,4121].contains x.levy ||
      (!x.componentOfOwnTaxableArticle && !(x.levy == 4081 && x.nonfuelGasolineMaterial)))
def leaseCeiling (x : MakerEvent) : Nat :=
  if x.levy == 4064 then x.fixedTaxCents?.getD 0 else
  taxOnPrice (if x.firstCoveredIsInitialLease then x.atFirstCoveredConstructive else x.atFirstCoveredFmv)
    x.firstCoveredBps
def leaseApplies (x : MakerEvent) := x.sameItemArmSalesAtQualifyingLease && x.fixedTaxCents?.isNone
def makerBase (x : MakerEvent) :=
  let p := x.price
  x.elected4223Price?.getD <|
    if x.event == .used then p.ordinaryManufacturerPrice else
    if x.event == .saleAfterLease && leaseApplies x && p.armsLength then actualMakerPrice p
    else taxableMakerPrice p
def fullSaleCharge (x : MakerEvent) :=
  x.fixedTaxCents?.getD (taxOnPrice (makerBase x) x.currentDueBps)
def dueOnEvent (x : MakerEvent) : Nat :=
  let cap := leaseCeiling x-x.alreadyPaid
  let installment := taxOnPrice x.payment x.currentDueBps
  let car := x.levy == 4064
  match x.event with
  | .sale => fullSaleCharge x
  | .installment | .conditionalSale | .chattel => installment
  | .transferredAccount =>
    let remainder := x.ifAllInstallmentsPaidTax-x.alreadyPaid
    min remainder (x.insolvencySaleAllocatedCap?.getD remainder)
  | .lease =>
    if car then
      if x.carFirstLease then min cap (nearestPrice (leaseCeiling x*x.payment) x.totalCarLeasePrice) else 0
    else if leaseApplies x then min installment cap
    else x.fixedTaxCents?.getD installment
  | .saleAfterLease =>
    if car then cap else if leaseApplies x then min cap (fullSaleCharge x) else fullSaleCharge x
  | .leaseCanceled => if car && x.carFirstLease then cap else 0
  | .used => if makerSelfUse x then fullSaleCharge x else 0

structure EventTax where
  saleBasisCents : Nat
  taxNowCents : Nat
  remainingLeaseCeilingCents : Option Nat
  deriving Repr, DecidableEq, ToJson
def pricedEvent (x : MakerEvent) : Option EventTax := do
  let p := x.price
  guard (p.exciseAndEstablishedExclusions+p.includedLocalAd ≤ p.invoice+p.extraPacking &&
    !(p.nonArmBelowFair && p.armsLength) && (!p.exclusiveRelatedChain || p.comparableToRetailer > 0) &&
    (x.levy != 4064 || (x.fixedTaxCents?.isSome &&
      (x.event != .lease || !x.carFirstLease || x.totalCarLeasePrice > 0))))
  let tax := dueOnEvent x
  let carry := x.event == .lease && (x.levy == 4064 || leaseApplies x)
  return ⟨makerBase x,tax,if carry then some (leaseCeiling x-x.alreadyPaid-tax) else none⟩

def priceUnderMakerRows (x : MakerEvent) : TradeRows :=
  let p := x.price
  let sale (b : Bool) := ratioIf b (makerBase x) 100
  let due (e : MakerAction) := ratioIf (x.event == e) (dueOnEvent x) 100
  let construct := constructiveCase p && !specialRetailer p
  let ad := ratioIf (p.includedLocalAd>0) (excludedAdCharge p) 100

  List.flatten
    [[[ratioIf true (rawMakerPrice p) 100],
      [sale construct],
      [sale (construct && p.retail)],
      [sale (construct && p.consignment)],
      [sale (construct && p.nonArmBelowFair)],
      [sale construct]],
     List.replicate 5 [sale (specialRetailer p)],
     List.replicate 4 [sale (construct && (independentPrice p).isSome)],
     List.replicate 5 [sale (construct && p.exclusiveRelatedChain)],
     List.replicate 3 [checkIf construct "Lowest independent price net of contract rights without volume threshold"],
     [[countIf true x.currentDueBps],
      [ratioIf (x.event == .lease && !leaseApplies x && x.levy != 4064) (dueOnEvent x) 100],
      [due .installment],
      [due .conditionalSale],
      [due .chattel],
      [countIf true x.currentDueBps],
      [due .transferredAccount],
      [due .transferredAccount],
      [ratioIf (x.event == .transferredAccount && x.insolvencySaleAllocatedCap?.isSome) (dueOnEvent x) 100],
      [due .transferredAccount]],
     List.replicate 4 [ad],
     [[ratioIf p.reachedFollowingMay (excludedAdCharge {p with reachedFollowingMay := false}-excludedAdCharge p : Nat) 100]],
     List.replicate 4 [ratioIf p.qualifyingSeparateRefundableAd p.calendarYTDAdCapacityBeforeCharge 100],
     [[valueIf (!p.qualifyingSeparateRefundableAd) 0]],
     List.replicate 4 [checkIf p.qualifyingSeparateRefundableAd "Purchaser arranged permitted media naming article and retail location"]]

def leasedArticleRows (x : MakerEvent) : TradeRows :=
  let sold := x.event == .saleAfterLease
  let lease := x.event == .lease
  let limit := leaseApplies x && (sold || lease)
  let remaining := leaseCeiling x-x.alreadyPaid
  let car := x.levy == 4064
  let charge (b : Bool) := ratioIf b (dueOnEvent x) 100
  let ceiling (b : Bool) := ratioIf b (leaseCeiling x) 100

  List.flatten
    [[[charge lease],
      [charge (lease && limit)],
      [ceiling limit],
      [ceiling (limit && x.firstCoveredIsInitialLease)],
      [ceiling (limit && !x.firstCoveredIsInitialLease)],
      [ceiling limit],
      [ceiling limit],
      [charge (sold && limit)],
      [ratioIf (sold && limit) remaining 100],
      [ratioIf (sold && limit) (fullSaleCharge x) 100],
      [ratioIf (sold && limit && x.price.armsLength) (actualMakerPrice x.price) 100],
      [charge (sold && limit && remaining==0)],
      [ceiling car],
      [charge (car && lease && x.carFirstLease)],
      [charge (car && lease && !x.carFirstLease)],
      [charge (car && lease && x.carFirstLease)],
      [charge (car && lease && x.carFirstLease)],
      [charge (car && remaining>0 && (sold || x.event == .leaseCanceled))],
      [charge (car && remaining==0 && sold)]],
     List.replicate 3 [ceiling car]]

def selfMadeUseRows (x : MakerEvent) : TradeRows :=
  let active := makerSelfUse x

  [[ratioIf (active && x.levy != 4071) (dueOnEvent x) 100],
   [ratioIf (active && x.levy == 4071) (dueOnEvent x) 100],
   [ratioIf active (makerBase x) 100]]

def invoice4216 : MakerEvent :=
  {event := .sale, levy := 4161, currentDueBps := 1000,
   price := {
     invoice := 10500, includedLocalAd := 500, qualifyingSeparateRefundableAd := true,
     calendarYTDAdCapacityBeforeCharge := 400, inTimeAdReimbursement := 100}}
def lease4217 : MakerEvent :=
  {invoice4216 with
   event := .lease, sameItemArmSalesAtQualifyingLease := true,
   atFirstCoveredConstructive := 10000, firstCoveredBps := 1000, alreadyPaid := 950, payment := 2000}
def use4218 : MakerEvent :=
  {invoice4216 with event := .used, price := {invoice := 0,ordinaryManufacturerPrice := 4000}}

theorem ad_reinstates_in_may :
    dueOnEvent invoice4216 = 1010 ∧
    dueOnEvent {invoice4216 with price := {invoice4216.price with reachedFollowingMay := true}} = 1040 :=
  by decide +kernel
theorem prior_leases_limit_sale :
    dueOnEvent lease4217 = 50 ∧
    dueOnEvent {lease4217 with event := .saleAfterLease, alreadyPaid := 1000} = 0 ∧
    dueOnEvent use4218 = 400 := by decide +kernel

def makerTimingCalcRule (k : String) (x : MakerEvent) : Option (Resolution EventTax) := do
  guard (["US:4216","US:4217","US:4218"].contains k)
  let r ← pricedEvent x
  return .onlyWhen true r r

theorem makerTimingCalc_exact (k : String) (x : MakerEvent) (r : EventTax) :
    resolve (makerTimingCalcRule k) x = some r ↔ permits (makerTimingCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ManufacturerPriceQuestion where
  | priceUnderMaker (facts : MakerEvent)
  | leasedArticle (facts : MakerEvent)
  | selfMadeUse (facts : MakerEvent)
  deriving Repr, ToJson, FromJson

def makerTimingPlan : ManufacturerPriceQuestion → Plan TradeEffect
  | .priceUnderMaker x => ⟨"US:4216",priceUnderMakerRows x⟩
  | .leasedArticle x => ⟨"US:4217",leasedArticleRows x⟩
  | .selfMadeUse x => ⟨"US:4218",selfMadeUseRows x⟩

abbrev makerTimingRule := readPlan makerTimingPlan
theorem makerTiming_cases (k : String) (x : ManufacturerPriceQuestion) (v : Judgments TradeEffect) :
    resolve (makerTimingRule k) x = some v ↔ permits (makerTimingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
