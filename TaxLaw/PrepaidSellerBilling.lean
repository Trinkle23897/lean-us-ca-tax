import TaxLaw.MarketEntries
import TaxLaw.EmergencySubscriberAccounts
import TaxLaw.QuarterReceipts
import TaxLaw.EnergyAccounts

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
structure MobileReceipts where
  collected : Nat := 0
  returned : Nat := 0
  remitted : Nat := 0
  priorCredit : Nat := 0
  otherReturnDue : Nat := 0
  worthless : Nat := 0
  paidOnWorthless : Nat := 0
  recovered : Nat := 0
  incomeChargeOff : Bool := false
  exemptFromIncomeFiling : Bool := false
  gaapChargeOff : Bool := false
  registered : Bool := false
  overpaid : Option California.Date := none
  creditReturn : Option California.Date := none
  deriving Repr, ToJson, FromJson

structure MobileDebt where
  billCents : Nat
  sellerGrossCents : Nat
  refundCents : Nat
  timelyStateCreditCents : Nat
  consumerDebtCents : Nat
  badDebtReliefCents : Nat
  deductionCents : Nat
  recoveredNextReturnCents : Nat
  retentionHundredths : Nat
  unpaidHundredths : Nat
  deriving DecidableEq, ToJson, Repr

/-- Collected and remitted amounts refer to the sale, before later recoveries. -/
def mobileReconciliation (stateCharge required retains : Bool) (bill : Nat) (x : MobileReceipts) : MobileDebt :=
  let refunded := min (x.collected-bill) x.returned
  let payment := x.collected-refunded
  let debt := max (if required then bill else 0) payment
  let bad := x.incomeChargeOff || (x.exemptFromIncomeFiling && x.gaapChargeOff)
  let (relief,deduction,recovered) :=
    Utilities.writtenOff (if required then bill-payment else 0)
      (if bad then x.worthless else 0) (min x.remitted x.paidOnWorthless) x.recovered
  let holdback := if retains then 2*min bill payment else 0
  let credit := if stateCharge then excessPhoneCredit x.remitted debt refunded x.priorCredit
    x.otherReturnDue x.overpaid x.creditReturn else 0
  let discharged := if x.registered then max payment x.remitted else x.remitted
  ⟨bill,debt,refunded,credit,bill-discharged,relief,deduction,recovered,holdback,
    100*(debt-relief)-(holdback+100*(x.remitted-deduction))⟩

def prepaidLocationPath (p : Telephone.Sites) : Option Nat :=
  if p.inPersonCalifornia.isSome then some 1
  else if p.shippingOrPickupCalifornia.isSome then some 2
  else if p.knownCaliforniaAddress.isSome then some 3
  else if p.providedCaliforniaAddress.isSome then some 4
  else if !p.anyAddressAvailable && p.numberCaliforniaLocation.isSome then some 5
  else none

structure PrepaidAccounts where
  stateCollected : MobileReceipts := {}
  locallyCollected : MobileReceipts := {}
  provider234 : Bool := false
  interconnected285 : Bool := false
  relatedRetailer : Bool := false
  servicesSupplier : Bool := false
  transmittedDirectly : Bool := false
  purchaseInAdvance : Bool := false
  bundlesData : Bool := false
  businessTransfer : Bool := false
  ordinanceAndContractConfirmed : Bool := false
  stateCombined : Bool := false
  combinedLabel : Bool := false
  separateStateDisplay : Bool := false
  separateStateRemittance : Bool := false
  localStatement : Bool := false
  locationGoodFaith : Bool := false
  reliedDepartment : Bool := false
  zipDueDiligenceCredible : Bool := false
  exactPaymentRemitted : Bool := false
  sellerSalesEFT : Bool := false
  authenticated : Bool := false
  separateLocalRemittance : Bool := false
  sale : Option Telephone.Prepaid := none
  deriving Repr, FromJson, ToJson

structure PrepaidEarnings where
  ticket : Option Telephone.Ticket
  stateDebt : Option MobileDebt
  localDebt : Option MobileDebt
  direct : Bool
  localSmall : Bool
  retailHere : Bool
  siteCode : Option Nat
  matchingSafeHarbor : Bool
  stateLabelOK : Bool
  stateQuarterBy : Option California.Date
  localQuarterBy : Option California.Date
  bundle : Bool
  minimalPhone : Bool
  deriving Repr, DecidableEq, ToJson

def remitPrepaid (x : PrepaidAccounts) : PrepaidEarnings :=
  let direct := x.sale.any (·.directSeller) ||
    (x.transmittedDirectly && (x.provider234 || x.interconnected285 || x.relatedRetailer || x.servicesSupplier))
  let bill := x.sale.bind fun p => (Telephone.checkout {p with directSeller := direct}).toOption
  let path := x.sale.bind (fun p => prepaidLocationPath p.sites)
  let resale := x.sale.any (fun p => !p.retailNotResale)
  let taxable := path.isSome && !resale
  let state := bill.map (fun q => mobileReconciliation true true false q.stateCents x.stateCollected)
  let district := bill.map (fun q =>
    mobileReconciliation false q.mustCollectLocal (!direct) q.netLocalCents x.locallyCollected)
  let date := (x.sale.filter fun p => p.purchased.valid2025).map (fun p => HistoricalLevies.monthFollowingEnd p.purchased)
  { ticket := bill
    stateDebt := state
    localDebt := district
    direct := direct
    localSmall := x.sale.any (fun p => Telephone.deMinimis direct p.lastYearLocalSubjectSalesCents)
    retailHere := taxable
    siteCode := path
    matchingSafeHarbor := taxable && !direct && x.locationGoodFaith && x.exactPaymentRemitted && (if path == some 1 then x.reliedDepartment else x.zipDueDiligenceCredible)
    stateLabelOK := if x.stateCombined then x.combinedLabel && x.separateStateRemittance else x.separateStateDisplay
    stateQuarterBy := date.filter (fun _ => taxable && !x.servicesSupplier)
    localQuarterBy := date.filter (fun _ => taxable && !direct && bill.any (fun q => q.mustCollectLocal || q.collectingLocalCents > 0 || x.locallyCollected.collected > 0))
    bundle := x.sale.any (fun p => match p.pricing with | .prepaidOrBundle _ => true | _ => false)
    minimalPhone := x.sale.any (fun p => match p.pricing with | .phone m c _ => m.any (· ≤ 10) || c.any (· ≤ 500) | _ => false) }

def applyRemitPrepaid (x : PrepaidAccounts) := some (remitPrepaid x)
def wirelessCounter (prior : Nat) : PrepaidAccounts :=
  {sale := some (Telephone.recharge prior), purchaseInAdvance := true, ordinanceAndContractConfirmed := true,
   locallyCollected := {collected := 750, registered := true}}

theorem seller_threshold_is_local :
    (remitPrepaid (wirelessCounter 499999)).localSmall = true ∧
    (remitPrepaid (wirelessCounter 500000)).localSmall = false ∧
    (remitPrepaid (wirelessCounter 499999)).localDebt.map (·.unpaidHundredths) = some 73500 ∧
    (remitPrepaid (wirelessCounter 499999)).stateDebt.map (·.billCents) = some 49 ∧
    (remitPrepaid (wirelessCounter 500000)).localQuarterBy = some ⟨2025,7,31⟩ := by decide +kernel

/-- CDTFA Special Notice L-973, 2025 San Francisco posted combined local rate. -/
def cityRecharge (april : Bool) : PrepaidAccounts :=
  let source := Telephone.recharge 500000
  let day : California.Date := if april then ⟨2025,4,1⟩ else ⟨2025,3,31⟩
  let city := {source.sites with inPersonCalifornia := some "San Francisco"}
  let price := if april then 1602 else 1580
  {sale := some {source with purchased := day, sites := city, cdtfaLocalAggregateBP := price},
   stateCollected := {collected := 49, registered := true},
   locallyCollected := {collected := price, registered := true},
   purchaseInAdvance := true, ordinanceAndContractConfirmed := true}

theorem posted_sf_recharge :
    (remitPrepaid (cityRecharge false)).ticket.map (·.netLocalCents) = some 1580 ∧
    (remitPrepaid (cityRecharge true)).ticket.map (·.netLocalCents) = some 1602 ∧
    (remitPrepaid (cityRecharge true)).ticket.map (·.stateCents) = some 49 := by decide +kernel

def prepaidPhone41028Rows (x : PrepaidAccounts) : TradeRows :=
  let v := remitPrepaid x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let loc (k : Nat) := ok (v.siteCode == some k)
  let known := v.siteCode.any (· > 1)

  [[centProjection v.ticket (fun z => z.stateCents)],
   [ok (!x.stateCombined && x.separateStateDisplay)],
   [ok (x.stateCombined && v.stateLabelOK)],
   [centProjection v.stateDebt (fun z => z.sellerGrossCents)],
   [centProjection v.stateDebt (·.refundCents), centProjection v.stateDebt (·.timelyStateCreditCents)],
   [centProjection v.stateDebt (fun z => z.consumerDebtCents)],
   [centProjection x.sale (fun z => min 49 z.eligibleOtherStateSurchargePaidCents)],
   [centProjection v.stateDebt (·.deductionCents), centProjection v.stateDebt (·.recoveredNextReturnCents)],
   [ok v.retailHere],
   [loc 1],
   [ok known],
   [loc 2],
   [loc 3],
   [loc 4],
   [loc 5],
   [day v.stateQuarterBy],
   [ok (!x.servicesSupplier && x.sellerSalesEFT)],
   [ok (x.sale.any (fun z => z.lifelineCertified && z.sellerLifelineAuthorized))],
   [ok (x.sale.any (fun z => z.lifelineCertified))],
   [ok (x.sale.any (fun z => z.sellerLifelineAuthorized))]]

def prepaidPhone42100Rows (x : PrepaidAccounts) : TradeRows :=
  let v := remitPrepaid x
  let ok (b : Bool) := traceIf b "Applicable"
  let retention := fractionProjection v.localDebt (fun z => (z.retentionHundredths,10000))
  let localAmount := centProjection v.ticket (·.netLocalCents)
  let locality := v.ticket.any (fun p => p.cityOrTaxArea.isSome)
  let prepaid := x.sale.isSome
  let provider := x.provider234 && prepaid

  [[traceIf prepaid "Local Prepaid Mobile Telephony Services Collection Act"],
   [ok prepaid],
   [traceIf prepaid "Communications and universal access"],
   [ok provider],
   [localAmount],
   [ok x.purchaseInAdvance],
   [retention],
   [ok locality],
   [traceIf prepaid "Uniform scope, collection and applicable tiers"]]

def prepaidPhone42101Rows (x : PrepaidAccounts) : TradeRows :=
  let v := remitPrepaid x
  let ok (b : Bool) := traceIf b "Applicable"
  let localAmount := centProjection v.ticket (·.netLocalCents)
  let locality := v.ticket.any (fun p => p.cityOrTaxArea.isSome)
  let prepaid := x.sale.isSome
  let sale := x.sale.any (·.retailNotResale)
  let provider := x.provider234 && prepaid

  [[ok prepaid],
   [traceIf prepaid "California Department of Tax and Fee Administration"],
   [ok v.direct],
   [ok x.provider234],
   [ok x.interconnected285],
   [ok x.relatedRetailer],
   [ok x.businessTransfer],
   [ok locality],
   [localAmount],
   [ok locality],
   [ok x.bundlesData],
   [ok prepaid],
   [ok x.ordinanceAndContractConfirmed],
   [ok prepaid],
   [ok sale],
   [ok x.purchaseInAdvance],
   [ok provider],
   [ok sale],
   [ok (prepaid && sale)]]

def prepaidPhone41007_5Rows (x : PrepaidAccounts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let prepaid := x.sale.isSome
  let sale := x.sale.any (·.retailNotResale)

  [[ok prepaid],
   [ok sale],
   [ok x.purchaseInAdvance],
   [ok sale],
   [ok (prepaid && sale)]]

def prepaidPhone41053_1Rows (x : PrepaidAccounts) : TradeRows :=
  let v := remitPrepaid x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.stateQuarterBy],
   [ok (v.stateQuarterBy.isSome && x.authenticated)]]

def prepaidPhone42101_7Rows (x : PrepaidAccounts) : TradeRows :=
  let v := remitPrepaid x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.localSmall],
   [centProjection x.sale (fun z => z.lastYearLocalSubjectSalesCents.sum)]]

def prepaidPhone42101_8Rows (x : PrepaidAccounts) : TradeRows :=
  let v := remitPrepaid x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let loc (k : Nat) := ok (v.siteCode == some k)
  let known := v.siteCode.any (· > 1)

  [[ok v.retailHere],
   [loc 1],
   [ok known],
   [loc 2],
   [loc 3],
   [loc 4],
   [loc 5],
   [loc 1],
   [num v.siteCode],
   [ok (v.siteCode == some 1 && v.matchingSafeHarbor)],
   [ok (known && v.matchingSafeHarbor)]]

def prepaidPhone42101_9Rows (x : PrepaidAccounts) : TradeRows :=
  let v := remitPrepaid x
  let ok (b : Bool) := traceIf b "Applicable"
  let price (use : Bool) := centProjection (v.ticket.filter fun _ => use) (·.eligibleBaseCents)

  [[price v.bundle],
   [price (!v.bundle)],
   [ok v.minimalPhone]]

def prepaidPhone42103_1Rows (x : PrepaidAccounts) : TradeRows :=
  let v := remitPrepaid x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let gross := centProjection v.localDebt (·.sellerGrossCents)
  let remit := fractionProjection v.localDebt (fun z => (z.unpaidHundredths,10000))

  [[gross],
   [day v.localQuarterBy, remit],
   [day v.localQuarterBy],
   [ok x.authenticated],
   [ok (!v.direct && v.localQuarterBy.isSome)]]

def mobileSalesCalcRule (k : String) (x : PrepaidAccounts) : Option (Resolution PrepaidEarnings) := do
  guard (["CA:41028@RTC41028.202351121","CA:42100@RTC42100.20201791","CA:42101@RTC42101.20201792","CA:41007.5@RTC41007.5.2019549","CA:41053.1@RTC41053.1.202143270","CA:42101.7@RTC42101.7.20201795","CA:42101.8@RTC42101.8.20201796","CA:42101.9@RTC42101.9.20201797","CA:42103.1@RTC42103.1.20201799"].contains k)
  let r ← applyRemitPrepaid x
  return .onlyWhen true r r

theorem mobileSalesCalc_exact (k : String) (x : PrepaidAccounts) (r : PrepaidEarnings) :
    resolve (mobileSalesCalcRule k) x = some r ↔ permits (mobileSalesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MobileSalesQuestion where
  | prepaidPhone41028 (facts : PrepaidAccounts)
  | prepaidPhone42100 (facts : PrepaidAccounts)
  | prepaidPhone42101 (facts : PrepaidAccounts)
  | prepaidPhone41007_5 (facts : PrepaidAccounts)
  | prepaidPhone41053_1 (facts : PrepaidAccounts)
  | prepaidPhone42101_7 (facts : PrepaidAccounts)
  | prepaidPhone42101_8 (facts : PrepaidAccounts)
  | prepaidPhone42101_9 (facts : PrepaidAccounts)
  | prepaidPhone42103_1 (facts : PrepaidAccounts)
  deriving Repr, ToJson, FromJson

def mobileSalesPlan : MobileSalesQuestion → Plan TradeEffect
  | .prepaidPhone41028 x => ⟨"CA:41028@RTC41028.202351121",prepaidPhone41028Rows x⟩
  | .prepaidPhone42100 x => ⟨"CA:42100@RTC42100.20201791",prepaidPhone42100Rows x⟩
  | .prepaidPhone42101 x => ⟨"CA:42101@RTC42101.20201792",prepaidPhone42101Rows x⟩
  | .prepaidPhone41007_5 x => ⟨"CA:41007.5@RTC41007.5.2019549",prepaidPhone41007_5Rows x⟩
  | .prepaidPhone41053_1 x => ⟨"CA:41053.1@RTC41053.1.202143270",prepaidPhone41053_1Rows x⟩
  | .prepaidPhone42101_7 x => ⟨"CA:42101.7@RTC42101.7.20201795",prepaidPhone42101_7Rows x⟩
  | .prepaidPhone42101_8 x => ⟨"CA:42101.8@RTC42101.8.20201796",prepaidPhone42101_8Rows x⟩
  | .prepaidPhone42101_9 x => ⟨"CA:42101.9@RTC42101.9.20201797",prepaidPhone42101_9Rows x⟩
  | .prepaidPhone42103_1 x => ⟨"CA:42103.1@RTC42103.1.20201799",prepaidPhone42103_1Rows x⟩

abbrev mobileSalesRule := readPlan mobileSalesPlan
theorem mobileSales_cases (k : String) (x : MobileSalesQuestion) (v : Judgments TradeEffect) :
    resolve (mobileSalesRule k) x = some v ↔ permits (mobileSalesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
