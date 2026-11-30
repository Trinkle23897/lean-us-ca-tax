import TaxLaw.MarketEntries
import TaxLaw.ShippingTaxes

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive PetroleumEvent where
  | usRefinery | naturalGasolineProduced | usEntry | domesticUse | domesticExport | outside
  deriving Repr, DecidableEq, ToJson, FromJson
structure PetroleumBill where
  year : Nat
  event : PetroleumEvent
  sameProductAlreadyTaxed : Bool
  extractionOnProductionPremises : Bool
  gallons : Nat
  returnedToSamePipeline : Nat
  pre1987PaymentsWithInterest : Nat
  transAlaskaTransferred : Nat
  fundPaymentsUsed : Nat
  wouldAllowAlaskaThisYear : Nat := 0
  aggregateWouldAllow4612e : Nat := 0
  cumulativeAllowed4612d : Nat := 0
  prior4612e : Nat := 0
  creditAllowedThisPeriodCents : Nat := 0
  unobligatedFundDollars : Nat := 0
  deriving Repr, ToJson, FromJson
def refineryReceipt (x : PetroleumBill) :=
  x.event == .usRefinery || x.event == .naturalGasolineProduced
def assessPetroleum (x : PetroleumBill) :=
  !x.sameProductAlreadyTaxed && x.event != .outside &&
    !(x.event == .domesticUse && x.extractionOnProductionPremises)
def hazardousBarrel (x : PetroleumBill) := if x.year == 2025 then 17 else 18
def spillBarrel (x : PetroleumBill) := if x.year == 2025 then 9 else 0
def unusedSpillFund (x : PetroleumBill) :=
  x.pre1987PaymentsWithInterest+x.transAlaskaTransferred-x.fundPaymentsUsed
def remainingAlaska (x : PetroleumBill) :=
  x.aggregateWouldAllow4612e-x.cumulativeAllowed4612d-x.prior4612e
def alaskaCredit (x : PetroleumBill) :=
  min x.wouldAllowAlaskaThisYear (remainingAlaska x)
def currentFundTransfer (x : PetroleumBill) :=
  min x.creditAllowedThisPeriodCents (100*(x.unobligatedFundDollars-1000000000))

structure PetroleumTaxes where
  statutoryCentsTimes42 : Nat
  pipelineCreditTimes42 : Nat
  spillCreditTimes42 : Nat
  collectedCentsTimes42 : Nat
  alaskaBusinessCreditCents : Nat
  fundTransferCents : Nat
  deriving Repr, DecidableEq, ToJson
/-- For domestic exports reflect the collection position in IRS AOD 2023-01
    (Trafigura) separately from the text of §4611(b). -/
def barrelAmounts (x : PetroleumBill) : PetroleumTaxes :=
  let taxable := assessPetroleum x
  let quantity := if taxable then x.gallons else 0
  let returned := if taxable && refineryReceipt x then min quantity x.returnedToSamePipeline else 0
  let per := hazardousBarrel x+spillBarrel x
  let collected := if x.event == .domesticExport then 0 else quantity-returned
  let credit := min (spillBarrel x*collected) (42*unusedSpillFund x)
  let net := if x.year == 2025 then SpecialExcise.charge42 ⟨true,false,collected,unusedSpillFund x⟩
    else hazardousBarrel x*collected
  ⟨quantity*per,returned*per,credit,net,alaskaCredit x,currentFundTransfer x⟩
def refineryAccount (x : PetroleumBill) : Option PetroleumTaxes :=
  if [2025,2026].contains x.year && x.returnedToSamePipeline ≤ x.gallons &&
    (refineryReceipt x || x.returnedToSamePipeline == 0) then some (barrelAmounts x) else none

def oilChargeRows (x : PetroleumBill) : TradeRows :=
  let due (b : Bool) := ratioIf (b && assessPetroleum x) (barrelAmounts x).statutoryCentsTimes42 4200
  let rate := ratioIf true (hazardousBarrel x) 100
  let spill := ratioIf true (spillBarrel x) 100
  let domestic := x.event == .domesticUse || x.event == .domesticExport

  List.flatten
    [[[due (refineryReceipt x || x.event == .usEntry)],
      [due (refineryReceipt x)],
      [due (x.event == .usEntry)]],
     List.replicate 4 [due domestic, traceIf (x.event == .domesticExport) "IRS does not collect under AOD 2023-01"],
     [[valueIf (x.event == .domesticUse && x.extractionOnProductionPremises) 0],
      [ratioIf true (hazardousBarrel x+spillBarrel x : Nat) 100],
      [rate],
      [spill],
      [ratioIf true (hazardousBarrel x+spillBarrel x : Nat) 100],
      [ratioIf true 164 1000],
      [spill],
      [traceIf false "Prior period"],
      [spill]],
     List.replicate 4 [rate],
     [[traceIf (refineryReceipt x) "Operator pays"],
      [traceIf (x.event == .usEntry) "Person entering pays"],
      [traceIf domestic "User or exporter under statutory text"],
      [traceIf false "Prior period"],
      [spill],
      [valueIf (x.year≥2026) 0]]]

def oilCreditRows (x : PetroleumBill) : TradeRows :=
  let v := barrelAmounts x
  let eligible (b : Bool) := traceIf b "Within statutory classification"
  let cents (n : Nat) := ratioIf true n 100

  List.flatten
    [[[eligible (assessPetroleum x)],
      [checkIf (assessPetroleum x) "Crude including condensates and natural gasoline"],
      [eligible (x.event == .domesticUse || x.event == .domesticExport)],
      [checkIf (assessPetroleum x) "Crude including condensates and natural gasoline"]],
     List.replicate 3 [checkIf (assessPetroleum x) "Statutory US includes possessions, zones and section 638"],
     [[eligible (refineryReceipt x)],
      [eligible (x.event == .naturalGasolineProduced)],
      [eligible x.extractionOnProductionPremises],
      [ratioIf true x.gallons 42],
      [ratioIf true v.collectedCentsTimes42 4200],
      [valueIf x.sameProductAlreadyTaxed 0]],
     List.replicate 3 [ratioIf (refineryReceipt x) x.returnedToSamePipeline 42],
     [[ratioIf (refineryReceipt x) v.pipelineCreditTimes42 4200, traceIf (x.returnedToSamePipeline>0) "Treat returned oil as untaxed"],
      [ratioIf true v.spillCreditTimes42 4200],
      [cents (unusedSpillFund x)],
      [cents x.pre1987PaymentsWithInterest],
      [cents x.pre1987PaymentsWithInterest],
      [cents x.fundPaymentsUsed],
      [cents x.transAlaskaTransferred],
      [cents v.alaskaBusinessCreditCents],
      [cents x.wouldAllowAlaskaThisYear],
      [cents (remainingAlaska x)],
      [cents (x.aggregateWouldAllow4612e-x.cumulativeAllowed4612d)],
      [cents x.prior4612e],
      [cents (x.aggregateWouldAllow4612e-x.cumulativeAllowed4612d)],
      [cents x.aggregateWouldAllow4612e],
      [cents x.cumulativeAllowed4612d],
      [cents v.fundTransferCents],
      [cents (x.creditAllowedThisPeriodCents-v.fundTransferCents)],
      [traceIf (alaskaCredit x>0) "No carry to year beginning through enactment"],
      [traceIf (assessPetroleum x) "7652(a)(3) and (b)(3) inapplicable"]]]

def oilWithReturn : PetroleumBill :=
  {year := 2025,event := .usRefinery,sameProductAlreadyTaxed := false,
   extractionOnProductionPremises := false,gallons := 84,returnedToSamePipeline := 21,
   pre1987PaymentsWithInterest := 50,transAlaskaTransferred := 0,fundPaymentsUsed := 31}
theorem fund_limited_and_sunset :
    (barrelAmounts oilWithReturn).collectedCentsTimes42 = 17*63 ∧
    (barrelAmounts {oilWithReturn with year := 2026}).collectedCentsTimes42 = 18*63 ∧
    (barrelAmounts {oilWithReturn with event := .domesticExport,returnedToSamePipeline := 0}).collectedCentsTimes42 = 0 :=
  by decide +kernel

def petroleumFundCalcRule (k : String) (x : PetroleumBill) : Option (Resolution PetroleumTaxes) := do
  guard (["US:4611","US:4612"].contains k)
  let r ← refineryAccount x
  return .onlyWhen true r r

theorem petroleumFundCalc_exact (k : String) (x : PetroleumBill) (r : PetroleumTaxes) :
    resolve (petroleumFundCalcRule k) x = some r ↔ permits (petroleumFundCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PetroleumQuestion where
  | oilCharge (facts : PetroleumBill)
  | oilCredit (facts : PetroleumBill)
  deriving Repr, ToJson, FromJson

def petroleumFundPlan : PetroleumQuestion → Plan TradeEffect
  | .oilCharge x => ⟨"US:4611",oilChargeRows x⟩
  | .oilCredit x => ⟨"US:4612",oilCreditRows x⟩

abbrev petroleumFundRule := readPlan petroleumFundPlan
theorem petroleumFund_cases (k : String) (x : PetroleumQuestion) (v : Judgments TradeEffect) :
    resolve (petroleumFundRule k) x = some v ↔ permits (petroleumFundRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
