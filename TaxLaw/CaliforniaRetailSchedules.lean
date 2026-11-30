import TaxLaw.MarketEntries
import TaxLaw.RetailReceipts
import TaxLaw.MarketTransition
import TaxLaw.QuarterExcise
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace HistoricalRetailInput
deriving instance Repr, ToJson, FromJson for RetailExcise.Prior, RetailExcise.Market
end HistoricalRetailInput
inductive HistoricalWeightClass where
  | flowers | leaves | fresh | approvedOther
  deriving Repr, DecidableEq, ToJson, FromJson

/-- CDTFA Special Taxes and Fees, cultivation schedule, cents per ounce. -/
def harvestCentsPerUnit (d : California.Date) (k : HistoricalWeightClass) : Option Nat :=
  if !d.valid || d.year < 2018 || d.stamp ≥ 20220701 then none else
  match k with
  | .flowers => some (if d.year ≤ 2019 then 925 else if d.year ≤ 2021 then 965 else 1008)
  | .leaves => some (if d.year ≤ 2019 then 275 else if d.year ≤ 2021 then 287 else 300)
  | .fresh => some (if d.year ≤ 2019 then 129 else if d.year ≤ 2021 then 135 else 141)
  | .approvedOther => none

structure CommercialRetailFacts where
  classification : HistoricalWeightClass := .flowers
  implementation : Option California.Date := none
  oldDebt : Nat := 0
  oldPaidOnSameGoodsBefore2023 : Nat := 0
  excessOnOld : Nat := 0
  returnedOnOld : Nat := 0
  alreadyRemittedOld : Nat := 0
  baseline : Nat := 0
  approvedExtraPPM : Nat := 0
  adjustmentYear : Nat := 0
  approvedRefundedCents : Nat := 0
  reverted : Bool := false
  authorizedDisplay : Bool := false
  retailSlip : Bool := false
  wholesaleSlip : Bool := false
  oldPaid : Bool := false
  freezeOperative : Bool := false
  approvalInformationAccessible : Bool := false
  appliedWithCertificates : Bool := false
  commercialReviewQualified : Bool := false
  product6012 : Bool := false
  licenseForSale : Bool := false
  manufacturer : Bool := false
  producer : Bool := false
  distributor : Bool := false
  microbusiness : Bool := false
  nonprofit : Bool := false
  cbdIsolate : Bool := false
  syntheticCannabinoid : Bool := false
  tangibleConsideration : Bool := false
  certifiedGift : Bool := false
  medicatedGiftQualified : Bool := false
  writtenRelief : Bool := false
  giftRecords : Bool := false
  sellerDiverted : Bool := false
  exemptSample : Bool := false
  wasSampleSold : Bool := false
  stampProgram : Bool := false
  removedNonwaste : Bool := false
  toDistributor : Bool := false
  toManufacturer : Bool := false
  substituteCollection : Bool := false
  purchase : Option RetailExcise.Purchase := none
  prior : Option RetailExcise.Prior := none
  legacy : Option RetailExcise.Market := none
  deriving Repr, FromJson, ToJson

structure CommercialRetailTaxes where
  current : Option RetailExcise.Slip
  oldMarketBase : Option Nat
  oldRetail : Option Nat
  oldSalesBase : Nat
  collectBy : Option California.Date
  credit : Option Nat
  toPay : Option Nat
  unapplied : Option Nat
  harvestRate : Option Nat
  rateYear : Nat
  prior : Option Nat
  suspended : Bool
  gift : Bool
  giftWindow : (California.Date × California.Date)
  sampleCommodity : Bool
  oldNet : Option Nat
  adjusted : Option Nat
  deriving Repr, DecidableEq, ToJson

def retailExciseLedger (x : CommercialRetailFacts) : CommercialRetailTaxes :=
  let order := if x.reverted then none else x.purchase.bind (fun p => (RetailExcise.compute p).toOption)
  let legacy := x.legacy.filter (RetailExcise.oldRetail (!x.reverted))
  let market := legacy.map RetailExcise.marketTax
  let giftStart := RetailExcise.giftStart x.implementation
  let giftEnd := Procedure.months giftStart 60
  let whenSold := x.prior.map (fun p => p.firstQualifyingTransfer.getD p.commercialEntry)
  let gift := x.certifiedGift && x.medicatedGiftQualified && whenSold.any
    (fun t => t.valid && giftStart.stamp ≤ t.stamp && t.stamp < giftEnd.stamp)
  let sample := x.exemptSample && whenSold.any (fun t => t.stamp ≥ 20220101)
  let excluded := (gift && !x.sellerDiverted) || (sample && !x.wasSampleSold)
  let suspended := !x.reverted && x.prior.any (fun p => p.commercialEntry.stamp ≥ 20220701 ||
                        p.firstQualifyingTransfer.any (fun t => t.stamp ≥ 20220701))
  let unitRate := x.prior.bind fun p => do
    let d := p.firstQualifyingTransfer.getD p.commercialEntry
    guard (p.commercialEntry.valid && d.valid && p.commercialEntry.year ≥ 2018)
    if suspended then return 0
    if x.classification == .approvedOther || (x.reverted && d.stamp ≥ 20220701) then
      return p.adjustedUnitCents
    harvestCentsPerUnit d x.classification
  let prior := x.prior.bind fun p => do
    let unit ← unitRate
    let full := {p with
      adjustedUnitCents := unit,
      designatedGiftOrExemptSample := excluded || (p.designatedGiftOrExemptSample && !x.wasSampleSold && !x.sellerDiverted)}
    return if RetailExcise.taxablePrior (!x.reverted) full then RetailExcise.weightCents full else 0
  let credit := order.map fun r => if x.purchase.any (fun p => p.licensedRetailer && !RetailExcise.noSale p.transfer)
    then x.oldPaidOnSameGoodsBefore2023 else 0
  let old := prior.getD 0 + (market.map Prod.fst).getD 0
  { current := order
    oldMarketBase := legacy.map RetailExcise.average
    oldRetail := market.map Prod.fst
    oldSalesBase := (legacy.map (fun q => RetailExcise.salesBase q.transfer q.receiptsCents (RetailExcise.marketTax q).1)).getD 0
    collectBy := market.map Prod.snd
    credit := credit
    toPay := order.map fun t => t.toRemitBeforePaymentsCents-credit.getD 0
    unapplied := order.map fun t => credit.getD 0-t.toRemitBeforePaymentsCents
    harvestRate := unitRate
    rateYear := (whenSold.map (·.year)).getD 0
    prior := prior
    suspended := suspended
    gift := gift
    giftWindow := (giftStart,giftEnd)
    sampleCommodity := sample
    oldNet := if x.returnedOnOld > x.excessOnOld || (x.prior.isSome && prior.isNone) || (x.legacy.isSome && market.isNone) then none else some (RetailExcise.debt old x.excessOnOld x.returnedOnOld-x.alreadyRemittedOld)
    adjusted := if x.adjustmentYear >= 2028 && x.adjustmentYear % 2 == 0 then some (RetailExcise.futurePPM x.approvedExtraPPM) else none }

def applyRetailExciseLedger (x : CommercialRetailFacts) := some (retailExciseLedger x)
def quarterSale (month : Nat) : CommercialRetailFacts :=
  {purchase := some (RetailExcise.sale month 1 .adult),
   prior := some ⟨⟨2022,7,1⟩,some ⟨2022,6,30⟩,false,false,1000,1008⟩}

theorem quarterly_retail_jumps :
   (retailExciseLedger (quarterSale 6)).toPay = some 1200 ∧
   (retailExciseLedger (quarterSale 7)).toPay = some 1520 ∧
   (retailExciseLedger (quarterSale 10)).toPay = some 1200 ∧
   (retailExciseLedger (quarterSale 10)).prior = some 0 := by decide +kernel

def commercialSchedule34010Rows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[traceIf true "Cannabis Tax Law"],
   [traceIf true "Cannabis Tax Law"],
   [val true x.baseline],
   [ok (x.legacy.any (fun z => !z.relatedOrOtherNonArmsLength))],
   [centProjection v.oldMarketBase (fun z => z)],
   [centProjection (x.legacy.filter fun t => !t.relatedOrOtherNonArmsLength) RetailExcise.average],
   [ok (x.freezeOperative && x.legacy.any (fun t => t.retail.stamp < 20210701))],
   [centProjection (x.legacy.filter (·.relatedOrOtherNonArmsLength)) (·.receiptsCents)],
   [ok x.product6012],
   [ok x.product6012],
   [ok (x.classification == .flowers)],
   [ok (x.classification == .leaves)],
   [ok x.licenseForSale],
   [ok x.cbdIsolate],
   [ok x.producer],
   [traceIf true "CDTFA"],
   [ok x.certifiedGift],
   [ok x.distributor],
   [ok x.commercialReviewQualified],
   [centProjection x.purchase (fun z => z.gross34011Cents)],
   [ok x.manufacturer],
   [ok x.medicatedGiftQualified],
   [ok x.microbusiness],
   [ok x.nonprofit],
   [ok x.purchase.isSome],
   [ok x.purchase.isSome],
   [ok x.tangibleConsideration],
   [val true x.baseline],
   [ok x.syntheticCannabinoid],
   [val true x.baseline],
   [ok x.legacy.isSome],
   [ok x.prior.isSome]]

def commercialSchedule34011ARows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let oldMedical := x.legacy.any (fun q => RetailExcise.medical q.transfer)
  let oldKind (k : RetailExcise.Transfer) := x.legacy.any (fun q => q.transfer == k)
  let legacy (old : Bool) := v.oldRetail.isSome && (if old then x.reverted || x.legacy.any (fun q => q.retail.stamp < 20220630) else !x.reverted)
  let historical (old : Bool) := pay (legacy old) (v.oldRetail.getD 0)

  [[historical true],
   [ok (legacy true && x.retailSlip)],
   [ok (legacy true && x.authorizedDisplay)],
   [day (if legacy true then v.collectBy else none)],
   [ok (legacy true && x.wholesaleSlip)],
   [traceIf (legacy true) "Separate sales and use tax"],
   [pay (legacy true) v.oldSalesBase],
   [ok (legacy true && x.oldPaid)],
   [ok (legacy true && oldMedical)],
   [ok (legacy true && oldKind .donation26071)],
   [ok (legacy true && oldKind .unsoldSample26153)],
   [ok (legacy true && oldKind .soldSampleByLicensee)]]

def commercialSchedule34011BRows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let oldKind (k : RetailExcise.Transfer) := x.legacy.any (fun q => q.transfer == k)
  let legacy (old : Bool) := v.oldRetail.isSome && (if old then x.reverted || x.legacy.any (fun q => q.retail.stamp < 20220630) else !x.reverted)
  let historical (old : Bool) := pay (legacy old) (v.oldRetail.getD 0)

  [[historical false],
   [ok (legacy false && x.retailSlip)],
   [ok (legacy false && x.authorizedDisplay)],
   [day (if legacy false then v.collectBy else none)],
   [ok (legacy false && x.wholesaleSlip)],
   [traceIf (legacy false) "Separate sales and use tax"],
   [pay (legacy false) v.oldSalesBase],
   [ok (legacy false && x.oldPaid)],
   [ok (legacy false && oldKind .donation26071)],
   [ok (legacy false && oldKind .unsoldSample26153)],
   [ok (legacy false && oldKind .soldSampleByLicensee)],
   [dateIf true ⟨2023,4,1⟩]]

def commercialSchedule34011_01Rows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[dateIf (x.oldDebt > 0) ⟨2023,4,1⟩,pay true x.oldDebt],
   [centProjection v.credit (fun z => z)]]

def commercialSchedule34011_1Rows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let application := x.purchase.bind RetailExcise.Purchase.approved

  [[centProjection v.current (fun z => z.retainedCents)],
   [ok x.appliedWithCertificates],
   [day (application.map (·.cdtfaNotice))],
   [ok (x.purchase.any (fun t => application.any (RetailExcise.eligible t.day)))],
   [day (application.bind (·.agencyNotifiedOfLoss))],
   [ok x.approvalInformationAccessible],
   [ok x.approvalInformationAccessible],
   [dateIf true ⟨2023,1,1⟩]]

def commercialSchedule34011_2Rows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let ok (b : Bool) := traceIf b "Applicable"
  let status (k : RetailExcise.Transfer) := ok (x.purchase.any (fun p => p.transfer == k))

  [[centProjection v.current (fun z => z.exciseCents)],
   [ok (v.current.any (fun z => z.excisePPM == 190000))],
   [fractionProjection v.adjusted (fun n => (Int.ofNat n,1000000))],
   [dateIf v.adjusted.isSome ⟨x.adjustmentYear,5,1⟩],
   [ok (v.current.any (fun z => z.buyerDischarged))],
   [centProjection v.toPay (fun z => z)],
   [ok (x.purchase.any (fun z => z.receiptSeparatelyStated))],
   [centProjection v.current (fun z => z.salesCents)],
   [centProjection v.current (fun z => z.salesBaseCents)],
   [ok (x.purchase.any (fun z => z.excisePaidAtSale))],
   [status .donation26071],
   [status .unsoldSample26153],
   [status .soldSampleByLicensee]]

def commercialSchedule34012ARows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let harvest (old : Bool) := v.prior.isSome && (if old then x.reverted || x.prior.any (fun p => p.commercialEntry.stamp < 20220630) else !x.reverted)
  let crop (old : Bool) := pay (harvest old) (v.prior.getD 0)
  let cropKind (old : Bool) (k : HistoricalWeightClass) := pay (harvest old && x.classification == k) (v.harvestRate.getD 0)

  [[crop true],
   [cropKind true .flowers],
   [cropKind true .leaves],
   [cropKind true .leaves],
   [cropKind true .fresh],
   [traceIf (harvest true && x.stampProgram) "review printed stamp or bag"],
   [traceIf (harvest true && x.stampProgram) "verify departmental design"],
   [traceIf (harvest true && x.stampProgram) "account for cost at purchase"],
   [traceIf (harvest true && x.stampProgram) "track by scanning"],
   [ok (harvest true && (x.wholesaleSlip || x.oldPaid))],
   [ok (harvest true && x.toDistributor)],
   [ok (harvest true && x.toManufacturer)],
   [ok (harvest true && x.substituteCollection)],
   [ok (harvest true && x.wholesaleSlip)],
   [pay (harvest true) x.approvedRefundedCents],
   [ok (harvest true && x.removedNonwaste && !x.certifiedGift && !x.exemptSample)],
   [ok (harvest true && x.prior.any (fun t => !t.personalOrMedical11362))],
   [centProjection (v.harvestRate.filter fun _ => harvest true && v.rateYear == 2020) id],
   [centProjection (v.harvestRate.filter fun _ => harvest true && v.rateYear == 2021) id],
   [centProjection (v.harvestRate.filter fun _ => harvest true && v.rateYear == 2022) id],
   [checkIf x.reverted "Review inflation adjustment in reverted schedule"],
   [traceIf (harvest true) "Enforcement by tax department"]]

def commercialSchedule34012BRows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let harvest (old : Bool) := v.prior.isSome && (if old then x.reverted || x.prior.any (fun p => p.commercialEntry.stamp < 20220630) else !x.reverted)
  let crop (old : Bool) := pay (harvest old) (v.prior.getD 0)
  let cropKind (old : Bool) (k : HistoricalWeightClass) := pay (harvest old && x.classification == k) (v.harvestRate.getD 0)

  [[crop false],
   [cropKind false .flowers],
   [cropKind false .leaves],
   [ok v.suspended],
   [ok (v.suspended && x.toManufacturer)],
   [ok (v.suspended && x.toDistributor)],
   [ok (v.suspended && x.microbusiness)],
   [dateIf true ⟨2022,7,1⟩],
   [cropKind false .leaves],
   [cropKind false .fresh],
   [traceIf (harvest false && x.stampProgram) "review printed stamp or bag"],
   [traceIf (harvest false && x.stampProgram) "verify departmental design"],
   [traceIf (harvest false && x.stampProgram) "account for cost at purchase"],
   [traceIf (harvest false && x.stampProgram) "track by scanning"],
   [ok (harvest false && (x.wholesaleSlip || x.oldPaid))],
   [ok (harvest false && x.toDistributor)],
   [ok (harvest false && x.toManufacturer)],
   [ok (harvest false && x.substituteCollection)],
   [ok (harvest false && x.wholesaleSlip)],
   [pay (harvest false) x.approvedRefundedCents],
   [ok (harvest false && x.removedNonwaste && !x.certifiedGift && !x.exemptSample)],
   [ok (harvest false && x.prior.any (fun t => !t.personalOrMedical11362))],
   [centProjection (v.harvestRate.filter fun _ => harvest false && v.rateYear == 2020) id],
   [centProjection (v.harvestRate.filter fun _ => harvest false && v.rateYear == 2021) id],
   [centProjection (v.harvestRate.filter fun _ => harvest false && v.rateYear == 2022) id],
   [traceIf (harvest false) "Enforcement by tax department"]]

def commercialSchedule34012_1Rows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let ok (b : Bool) := traceIf b "Applicable"
  let exempt := v.gift && !x.sellerDiverted

  [[ok exempt],
   [ok (v.gift && x.writtenRelief && x.sellerDiverted)],
   [ok exempt],
   [ok x.giftRecords],
   [ok exempt],
   [ok x.medicatedGiftQualified],
   [dateIf true v.giftWindow.1],
   [dateIf true v.giftWindow.2]]

def commercialSchedule34012_2Rows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[ok (v.sampleCommodity && !x.wasSampleSold)],
   [traceIf v.sampleCommodity "Follow exemption procedure"],
   [pay (v.sampleCommodity && x.wasSampleSold && v.prior.isSome) (v.prior.getD 0)],
   [traceIf v.sampleCommodity "Emergency regulations authorized"]]

def commercialSchedule34012_3Rows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x

  [[centProjection v.current (fun z => z.debtBeforeOffsetCents)],
   [dateIf true ⟨2023,1,1⟩]]

def commercialSchedule34012_5Rows (x : CommercialRetailFacts) : TradeRows :=
  let v := retailExciseLedger x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[centProjection v.oldNet (fun z => z)],
   [pay (x.returnedOnOld ≤ x.excessOnOld) x.returnedOnOld],
   [centProjection v.oldNet (fun z => z)]]

def retailTransitionTaxCalcRule (k : String) (x : CommercialRetailFacts) : Option (Resolution CommercialRetailTaxes) := do
  guard (["CA:34010@RTC34010.202524848","CA:34011@RTC34011.202170112","CA:34011@RTC34011.20225619","CA:34011.01@RTC34011.01.20225620","CA:34011.1@RTC34011.1.20225621","CA:34011.2@RTC34011.2.20251271","CA:34012@RTC34012.202170113","CA:34012@RTC34012.20225623","CA:34012.1@RTC34012.1.201983712","CA:34012.2@RTC34012.2.202170114","CA:34012.3@RTC34012.3.20225624","CA:34012.5@RTC34012.5.20225625"].contains k)
  let r ← applyRetailExciseLedger x
  return .onlyWhen true r r

theorem retailTransitionTaxCalc_exact (k : String) (x : CommercialRetailFacts) (r : CommercialRetailTaxes) :
    resolve (retailTransitionTaxCalcRule k) x = some r ↔ permits (retailTransitionTaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RetailTransitionTaxQuestion where
  | commercialSchedule34010 (facts : CommercialRetailFacts)
  | commercialSchedule34011A (facts : CommercialRetailFacts)
  | commercialSchedule34011B (facts : CommercialRetailFacts)
  | commercialSchedule34011_01 (facts : CommercialRetailFacts)
  | commercialSchedule34011_1 (facts : CommercialRetailFacts)
  | commercialSchedule34011_2 (facts : CommercialRetailFacts)
  | commercialSchedule34012A (facts : CommercialRetailFacts)
  | commercialSchedule34012B (facts : CommercialRetailFacts)
  | commercialSchedule34012_1 (facts : CommercialRetailFacts)
  | commercialSchedule34012_2 (facts : CommercialRetailFacts)
  | commercialSchedule34012_3 (facts : CommercialRetailFacts)
  | commercialSchedule34012_5 (facts : CommercialRetailFacts)
  deriving Repr, ToJson, FromJson

def retailTransitionTaxPlan : RetailTransitionTaxQuestion → Plan TradeEffect
  | .commercialSchedule34010 x => ⟨"CA:34010@RTC34010.202524848",commercialSchedule34010Rows x⟩
  | .commercialSchedule34011A x => ⟨"CA:34011@RTC34011.202170112",commercialSchedule34011ARows x⟩
  | .commercialSchedule34011B x => ⟨"CA:34011@RTC34011.20225619",commercialSchedule34011BRows x⟩
  | .commercialSchedule34011_01 x => ⟨"CA:34011.01@RTC34011.01.20225620",commercialSchedule34011_01Rows x⟩
  | .commercialSchedule34011_1 x => ⟨"CA:34011.1@RTC34011.1.20225621",commercialSchedule34011_1Rows x⟩
  | .commercialSchedule34011_2 x => ⟨"CA:34011.2@RTC34011.2.20251271",commercialSchedule34011_2Rows x⟩
  | .commercialSchedule34012A x => ⟨"CA:34012@RTC34012.202170113",commercialSchedule34012ARows x⟩
  | .commercialSchedule34012B x => ⟨"CA:34012@RTC34012.20225623",commercialSchedule34012BRows x⟩
  | .commercialSchedule34012_1 x => ⟨"CA:34012.1@RTC34012.1.201983712",commercialSchedule34012_1Rows x⟩
  | .commercialSchedule34012_2 x => ⟨"CA:34012.2@RTC34012.2.202170114",commercialSchedule34012_2Rows x⟩
  | .commercialSchedule34012_3 x => ⟨"CA:34012.3@RTC34012.3.20225624",commercialSchedule34012_3Rows x⟩
  | .commercialSchedule34012_5 x => ⟨"CA:34012.5@RTC34012.5.20225625",commercialSchedule34012_5Rows x⟩

abbrev retailTransitionTaxRule := readPlan retailTransitionTaxPlan
theorem retailTransitionTax_cases (k : String) (x : RetailTransitionTaxQuestion) (v : Judgments TradeEffect) :
    resolve (retailTransitionTaxRule k) x = some v ↔ permits (retailTransitionTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
