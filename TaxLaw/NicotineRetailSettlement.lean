import TaxLaw.MarketEntries
import TaxLaw.CaliforniaExciseDistribution
import TaxLaw.TradeViolations
import TaxLaw.QuarterReceipts
import TaxLaw.DirectoryDuties

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure VaporRetailSale where
  noticeDays : Nat := 0
  revenueDollars : Nat := 0
  refundsDollars : Nat := 0
  costsDollars : Nat := 0
  loanAlreadyPaid : Nat := 0
  estimated2022 : Nat := 0
  reported2022 : Nat := 0
  estimated2023 : Nat := 0
  reported2023 : Nat := 0
  operatingPart : Bool := false
  retailer6015 : Bool := false
  machinesOrSpecialSale : Bool := false
  signsTaxInclusive : Bool := false
  authenticated : Bool := false
  electronicPermit : Bool := false
  hearing : Bool := false
  noticeProperWritten : Bool := false
  personalOrStatutoryMail : Bool := false
  violation : Bool := false
  sellerPermitLost : Bool := false
  licenseLost : Bool := false
  decisionWritten : Bool := false
  revoked : Bool := false
  suspended : Bool := false
  satisfied : Bool := false
  issuePermit : Bool := false
  quarterlyStatements : Bool := false
  transmittedQuarterly : Bool := false
  designatedCommittees : Bool := false
  alternativePeriodDue : Option California.Date := none
  reportDelivered : Option California.Date := none
  fullLoanPaid : Option California.Date := none
  checkout : Option TobaccoLaw.Checkout := none
  distribution : Option DistributorStatement := none
  deriving Repr, FromJson, ToJson

structure VaporRetailTax where
  retailer : Bool
  nicotine : Bool
  subject : Bool
  retail : Option TobaccoLaw.SplitTax
  wholesale : Option TobaccoTransactionTax
  retailerDue : Option California.Date
  maySuspend : Bool
  mayReissue : Bool
  feeDollars : Nat
  netFundDollars : Nat
  loanApplied : Nat
  loanRemaining : Nat
  sharesMillidollars : Option (List Nat)
  loanTimely : Bool
  reportTimely : Bool
  varianceDollars : (Int × Int)
  deriving Repr, DecidableEq, ToJson

def closeVaporSale (x : VaporRetailSale) : VaporRetailTax :=
  let retailer := x.retailer6015 || x.machinesOrSpecialSale
  let product := x.checkout.any (fun q => TobaccoLaw.product q.kind)
  let active := retailer && product && x.checkout.any (fun q => q.retailSale && q.day.valid2025)
  let tax := (x.checkout.filter (fun _ => retailer)).bind TobaccoLaw.retailTotal
  let due := if active then (x.alternativePeriodDue.filter (·.valid)).orElse fun _ =>
    x.checkout.map (fun p => HistoricalLevies.monthFollowingEnd p.day) else none
  let suspend := TobaccoLaw.maySuspend
    (x.hearing,x.noticeProperWritten && x.personalOrStatutoryMail,x.noticeDays,x.violation,x.sellerPermitLost,x.licenseLost)
  let reissue := Stamped.reissue false x.revoked x.suspended x.satisfied
  let net := x.revenueDollars-x.refundsDollars-x.costsDollars
  let remaining := 3000000-x.loanAlreadyPaid
  let amount := min remaining net
  { retailer := retailer
    nicotine := product
    subject := active
    retail := tax
    wholesale := x.distribution.map postDistribution
    retailerDue := due
    maySuspend := suspend
    mayReissue := reissue
    feeDollars := if reissue && x.issuePermit && (x.revoked || x.suspended) then 100 else 0
    netFundDollars := net
    loanApplied := amount
    loanRemaining := remaining-amount
    sharesMillidollars := TobaccoLaw.fundShares (amount == remaining,net-amount)
    loanTimely := x.fullLoanPaid.any (fun t => t.valid && t.stamp ≤ 20230630)
    reportTimely := x.designatedCommittees && x.reportDelivered.any (fun t => t.valid && t.stamp ≤ 20240701)
    varianceDollars := (Int.ofNat x.estimated2022 - x.reported2022,Int.ofNat x.estimated2023 - x.reported2023) }

def applyCloseVaporSale (x : VaporRetailSale) := some (closeVaporSale x)
def nicotineTicket (subject : Bool) : VaporRetailSale :=
  let t := TobaccoLaw.retailLot subject none
  let wholesale : StateNicotineOrder :=
    {day := t.day, electronic := some t.kind, wholesaleCents := 4000,
     event := .sale, distributionHere := true, homogeneousVerified := true}
  {retailer6015 := true, checkout := some t, distribution := some {otherOrder := some wholesale},
   loanAlreadyPaid := 2900000, revenueDollars := 105000}

theorem independent_nicotine_charges :
    (closeVaporSale (nicotineTicket true)).retail.map (·.exciseUnits) = some 800000 ∧
    (closeVaporSale (nicotineTicket true)).retail.map (·.salesCents) = some 580 ∧
    (closeVaporSale (nicotineTicket true)).wholesale.bind (·.stateUnits) = some 211680000 ∧
    (closeVaporSale (nicotineTicket false)).retail.map (·.exciseUnits) = some 0 ∧
    (closeVaporSale (nicotineTicket true)).sharesMillidollars.map List.sum = some 5000000 := by decide +kernel

def vaporSale31001Rows (x : VaporRetailSale) : TradeRows :=
  let v := closeVaporSale x
  let ok (b : Bool) := traceIf b "Applicable"
  let tax := fractionProjection v.retail (fun z => (z.exciseUnits,80000))
  let device := x.checkout.any (fun p => p.kind.deliveryDeviceOrOperatingPartWithNicotineLiquid)

  [[ok v.subject],
   [tax],
   [traceIf x.checkout.isSome "California Department of Tax and Fee Administration"],
   [ok v.nicotine],
   [ok (device && !x.operatingPart)],
   [ok (device && x.operatingPart)],
   [ok (x.checkout.any (fun z => z.kind.aerosolDeliverableNicotineSubstance))],
   [ok (x.checkout.any (fun z => z.kind.fdaApprovedAndMarketedAndSoldSolelyForApprovedTherapy))],
   [ok (x.checkout.any (fun z => TobaccoLaw.presumption z))],
   [ok x.checkout.isSome],
   [ok v.subject],
   [ok v.retailer],
   [ok x.machinesOrSpecialSale],
   [ok (x.checkout.any (fun z => z.retailSale))],
   [centProjection x.checkout (fun z => z.salesPriceCents)],
   [ok (x.checkout.any (fun z => (TobaccoLaw.collect z) == some true))]]

def vaporSale31002Rows (x : VaporRetailSale) : TradeRows :=
  let v := closeVaporSale x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let taxable := v.retail.any (fun t => t.exciseUnits > 0)
  let tax := fractionProjection v.retail (fun z => (z.exciseUnits,80000))

  [[tax],
   [ok (x.checkout.any (fun z => TobaccoLaw.presumption z))],
   [ok (x.checkout.any (fun z => z.retailerHere))],
   [ok (x.checkout.any (fun z => z.shippedHere))],
   [ok taxable],
   [ok x.signsTaxInclusive],
   [traceIf taxable "Fee Collection Procedures Law"],
   [ok (v.retailer && v.subject)],
   [fractionProjection v.retail (fun z => (z.maxRetainUnits,80000)), fractionProjection v.retail (fun z => (z.minimumRemitUnits,80000))],
   [day v.retailerDue],
   [day v.retailerDue],
   [ok x.authenticated],
   [day x.alternativePeriodDue],
   [centProjection x.checkout (fun z => z.unrefundedErroneouslyCollectedCents)],
   [ok x.electronicPermit],
   [traceIf v.subject "Administration, reporting, refunds and appeals"],
   [traceIf v.subject "Emergency regulation under Chapter 3.5"],
   [traceIf v.subject "Emergency regulation under Chapter 3.5"]]

def vaporSale31004Rows (x : VaporRetailSale) : TradeRows :=
  let v := closeVaporSale x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok v.maySuspend],
   [ok x.violation],
   [ok x.sellerPermitLost],
   [ok x.licenseLost],
   [ok x.decisionWritten],
   [ok x.personalOrStatutoryMail],
   [ok v.mayReissue],
   [val x.issuePermit v.feeDollars]]

def vaporSale31005Rows (x : VaporRetailSale) : TradeRows :=
  let v := closeVaporSale x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let share (k : Nat) := fractionProjection v.sharesMillidollars (fun z => (Int.ofNat (z[k]?.getD 0),1000))

  [[val true v.netFundDollars],
   [ok v.sharesMillidollars.isSome],
   [share 0],
   [share 1],
   [ratioIf v.sharesMillidollars.isSome (48*(v.netFundDollars-v.loanApplied)) 100],
   [share 2, share 3],
   [share 4],
   [share 5],
   [share 6],
   [ok x.transmittedQuarterly],
   [ok x.quarterlyStatements],
   [val true v.loanApplied, ok v.loanTimely],
   [val true v.loanRemaining]]

def vaporSale31008Rows (x : VaporRetailSale) : TradeRows :=
  let v := closeVaporSale x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.reportTimely],
   [valueIf true v.varianceDollars.1, valueIf true v.varianceDollars.2]]

def vaporRetailCalcRule (k : String) (x : VaporRetailSale) : Option (Resolution VaporRetailTax) := do
  guard (["CA:31001@RTC31001.20214893","CA:31002@RTC31002.20214893","CA:31004@RTC31004.20214893","CA:31005@RTC31005.2022465","CA:31008@RTC31008.20214893"].contains k)
  let r ← applyCloseVaporSale x
  return .onlyWhen true r r

theorem vaporRetailCalc_exact (k : String) (x : VaporRetailSale) (r : VaporRetailTax) :
    resolve (vaporRetailCalcRule k) x = some r ↔ permits (vaporRetailCalcRule k) x r :=
  prescribed_effect _ _ _

inductive VaporRetailQuestion where
  | vaporSale31001 (facts : VaporRetailSale)
  | vaporSale31002 (facts : VaporRetailSale)
  | vaporSale31004 (facts : VaporRetailSale)
  | vaporSale31005 (facts : VaporRetailSale)
  | vaporSale31008 (facts : VaporRetailSale)
  deriving Repr, ToJson, FromJson

def vaporRetailPlan : VaporRetailQuestion → Plan TradeEffect
  | .vaporSale31001 x => ⟨"CA:31001@RTC31001.20214893",vaporSale31001Rows x⟩
  | .vaporSale31002 x => ⟨"CA:31002@RTC31002.20214893",vaporSale31002Rows x⟩
  | .vaporSale31004 x => ⟨"CA:31004@RTC31004.20214893",vaporSale31004Rows x⟩
  | .vaporSale31005 x => ⟨"CA:31005@RTC31005.2022465",vaporSale31005Rows x⟩
  | .vaporSale31008 x => ⟨"CA:31008@RTC31008.20214893",vaporSale31008Rows x⟩

abbrev vaporRetailRule := readPlan vaporRetailPlan
theorem vaporRetail_cases (k : String) (x : VaporRetailQuestion) (v : Judgments TradeEffect) :
    resolve (vaporRetailRule k) x = some v ↔ permits (vaporRetailRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
