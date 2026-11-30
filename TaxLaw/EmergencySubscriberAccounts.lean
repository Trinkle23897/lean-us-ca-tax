import TaxLaw.MarketEntries
import TaxLaw.PrepaidCharges
import TaxLaw.ServiceLines
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive SubscriberMode where
  | land | wireless | broadband
  deriving Repr, DecidableEq, ToJson, FromJson
structure CommunicationSite where
  mode : SubscriberMode := .land
  totalOutwardAndInward : Nat := 0
  inwardOnly : Nat := 0
  simultaneous : Nat := 0
  assignedNumbers : Nat := 0
  landExchangeHere : Bool := false
  available911 : Bool := false
  available988 : Bool := false
  commercialRadio : Bool := false
  endUserOrContractingUser : Bool := false
  primaryStreetInCA : Bool := false
  primaryRepresentative : Bool := false
  homeArea : Bool := false
  taxingJurisdiction : Bool := false
  homeBilled : Bool := false
  buysForResale : Bool := false
  servingCarrier : Bool := false
  prepaid : Bool := false
  twoWayRealTimeIP : Bool := false
  realTimeOrTwoWay : Bool := false
  internetBroadband : Bool := false
  network : Bool := false
  equipment : Bool := false
  converted : Bool := false
  fccRequired : Bool := false
  deriving Repr, ToJson, FromJson

def certifiedIPService (s : CommunicationSite) :=
  Telephone.voip s.twoWayRealTimeIP s.internetBroadband s.network s.equipment s.converted s.fccRequired

def primaryUserSite (s : CommunicationSite) :=
  s.endUserOrContractingUser && !s.buysForResale && !s.servingCarrier &&
  s.primaryRepresentative && s.primaryStreetInCA && (s.mode != .wireless || s.homeArea)

def emergencyAccess (s : CommunicationSite) : Telephone.Access :=
  let outward := s.totalOutwardAndInward - s.inwardOnly
  let contact := s.available911 || s.available988
  match s.mode with
  | .land => .land (s.landExchangeHere && contact) outward s.simultaneous
  | .wireless => .mobile (s.commercialRadio && !s.prepaid && primaryUserSite s && contact) s.assignedNumbers
  | .broadband => .broadband (primaryUserSite s && certifiedIPService s) outward s.simultaneous

/-- Apply a previously paid and returned excess against another timely return. -/
def excessPhoneCredit (paid debt returned prior available : Nat)
    (overpayment claim : Option California.Date) : Nat :=
  let timely := overpayment.any fun d => d.valid && claim.any fun t =>
    t.valid && d.stamp ≤ t.stamp && t.stamp ≤ (Procedure.months d 36).stamp
  if timely then min available (min (paid-debt) returned - prior) else 0

structure ServiceBillingFacts where
  surchargeCollectedCents : Nat := 0
  actuallyReturnedCents : Nat := 0
  paidToStateCents : Nat := 0
  otherReturnDueCents : Nat := 0
  creditAlreadyAllowedCents : Nat := 0
  unpaidRefusalCents : Nat := 0
  publicAgency : Bool := false
  nonprofitHospital : Bool := false
  nonprofitEducation : Bool := false
  publicLine : Bool := false
  lifeline : Bool := false
  free : Bool := false
  billsCustomer : Bool := false
  collectedRegularPeriod : Bool := false
  combined : Bool := false
  billingSeparate : Bool := false
  remitsSeparately : Bool := false
  informsAndOffersAccess : Bool := false
  competitivelyNeutral : Bool := false
  differentSupplier : Bool := false
  collected : Option California.Date := none
  overpaid : Option California.Date := none
  claim : Option California.Date := none
  itemLabel : String := ""
  site : Option CommunicationSite := none
  service : Option Telephone.Subscription := none
  prepay : Option Telephone.Prepaid := none
  deriving Repr, FromJson, ToJson

structure ServiceBillingStatement where
  exemptCustomer : Bool
  exemptLine : Bool
  emergencyLines : Option Nat
  subscriber : Option Telephone.Charges
  prepayment : Option Telephone.Ticket
  customerInvoiceCents : Option Nat
  collector : Bool
  billsProperly : Bool
  debtToStateCents : Option Nat
  outstandingCents : Option Nat
  refundedCents : Option Nat
  otherCreditCents : Option Nat
  claimLastDay : Option California.Date
  returnDue : Option California.Date
  reportRefusal : Bool
  deriving Repr, DecidableEq, ToJson

def settleServiceBilling (x : ServiceBillingFacts) : ServiceBillingStatement :=
  let exemptCustomer := Telephone.excludedPerson x.publicAgency x.nonprofitHospital x.nonprofitEducation
  let exemptLine := x.publicLine || x.lifeline || x.free
  let classified := x.service.map fun s =>
    {s with
      line := (x.site.map emergencyAccess).getD s.line
      excludedPersonOrConstitutionallyExempt := exemptCustomer || s.excludedPersonOrConstitutionallyExempt
      lifelineOrPublicOrNoCharge := exemptLine || s.lifelineOrPublicOrNoCharge}
  let charges := classified.bind (fun s => (Telephone.bill s).toOption)
  let invoice := (charges.bind (·.surcharges911and988Cents)).map (fun (a,b) => a+b)
  let collector := x.billsCustomer && x.collectedRegularPeriod
  let required := invoice.map (fun n => if collector then n else 0)
  let returned := required.map fun n => min (x.surchargeCollectedCents-n) x.actuallyReturnedCents
  let debt := required.map (fun n => max n (x.surchargeCollectedCents-x.actuallyReturnedCents))
  let credit := debt.map fun n =>
    excessPhoneCredit x.paidToStateCents n (returned.getD 0) x.creditAlreadyAllowedCents
      x.otherReturnDueCents x.overpaid x.claim
  { exemptCustomer := exemptCustomer
    exemptLine := exemptLine || x.service.any (·.lifelineOrPublicOrNoCharge)
    emergencyLines := classified.map (fun s => Telephone.entries s.line)
    subscriber := charges
    prepayment := x.prepay.bind (fun p => (Telephone.checkout {p with subjectConsumerNoConstitutionalBar := p.subjectConsumerNoConstitutionalBar && !exemptCustomer}).toOption)
    customerInvoiceCents := invoice
    collector := collector
    billsProperly := if x.combined then x.itemLabel == "911/988 Surcharge" && x.remitsSeparately else x.billingSeparate
    debtToStateCents := debt
    outstandingCents := debt.map (fun n => n - x.paidToStateCents)
    refundedCents := returned
    otherCreditCents := credit
    claimLastDay := (x.overpaid.filter (·.valid)).map (fun d => Procedure.months d 36)
    returnDue := (x.collected.filter (fun d => d.valid && x.billsCustomer)).map (fun d => Procedure.monthEndAfter d 2)
    reportRefusal := x.unpaidRefusalCents ≥ 300 }

def applySettleServiceBilling (x : ServiceBillingFacts) := some (settleServiceBilling x)
def chargingLines (capacity : Nat) : ServiceBillingFacts :=
  {site := some {landExchangeHere := true, available911 := true,
                 totalOutwardAndInward := 6, inwardOnly := 1, simultaneous := capacity},
   service := some (Telephone.telephone false), billsCustomer := true, collectedRegularPeriod := true,
   collected := some ⟨2025,12,1⟩, overpaid := some ⟨2025,12,1⟩, claim := some ⟨2028,12,1⟩,
   surchargeCollectedCents := 150, paidToStateCents := 150, actuallyReturnedCents := 50,
   otherReturnDueCents := 60, unpaidRefusalCents := 300}

theorem telephone_debt_and_credit :
    (settleServiceBilling (chargingLines 2)).customerInvoiceCents = some 98 ∧
    (settleServiceBilling (chargingLines 2)).debtToStateCents = some 100 ∧
    (settleServiceBilling (chargingLines 2)).otherCreditCents = some 50 ∧
    (settleServiceBilling {chargingLines 2 with claim := some ⟨2028,12,2⟩}).otherCreditCents = some 0 ∧
    (settleServiceBilling (chargingLines 9)).customerInvoiceCents = some 245 ∧
    (settleServiceBilling (chargingLines 2)).returnDue = some ⟨2026,2,28⟩ := by decide +kernel

def phoneLines41003Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (!v.exemptCustomer)],
   [ok v.exemptCustomer]]

def phoneLines41007Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let access := v.emergencyLines.any (· > 0)
  let effective := dateIf true ⟨2020,1,1⟩

  [[ok access],
   [effective]]

def phoneLines41009Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let access := v.emergencyLines.any (· > 0)
  let effective := dateIf true ⟨2020,1,1⟩

  [[ok (access && !v.exemptCustomer && !v.exemptLine)],
   [effective]]

def phoneLines41020Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let mobile := x.site.any (fun z => z.mode == .wireless)
  let broadband := x.site.any (fun z => z.mode == .broadband)
  let amount := centProjection v.customerInvoiceCents id
  let part := traceIf x.site.isSome "Definition limited to Part 20"

  [[amount],
   [ok (v.customerInvoiceCents.any (· > 0))],
   [centProjection v.prepayment (fun z => z.stateCents)],
   [ok (x.site.any (fun z => (mobile || broadband) && !z.primaryStreetInCA))],
   [ok (x.site.any (fun z => mobile && !z.primaryStreetInCA))],
   [ok (x.site.any (fun z => broadband && !z.primaryStreetInCA))],
   [part],
   [ok (x.site.any (fun z => mobile && z.commercialRadio))],
   [ok (x.site.any (fun z => z.endUserOrContractingUser && !z.buysForResale && !z.servingCarrier))],
   [ok (x.site.any (fun z => mobile && z.homeBilled))],
   [ok (x.site.any (fun z => z.homeArea))],
   [ok (x.site.any (fun z => z.commercialRadio))],
   [ok (x.site.any (fun z => primaryUserSite z))],
   [ok (x.site.any (fun z => z.primaryRepresentative))],
   [ok (x.site.any (fun z => mobile && z.homeArea))],
   [ok (x.site.any (fun z => z.buysForResale && !z.servingCarrier))],
   [ok (x.site.any (fun z => z.servingCarrier))],
   [ok (x.site.any (fun z => z.servingCarrier))],
   [ok (x.site.any (fun z => z.taxingJurisdiction && z.homeBilled))],
   [ok (x.site.any (fun z => broadband && z.endUserOrContractingUser))]]

def phoneLines41021Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[ok v.collector],
   [num (v.subscriber.map (fun z => z.countBeforeRuling))]]

def phoneLines41022Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (!x.combined && v.billsProperly)],
   [ok (x.combined && v.billsProperly)]]

def phoneLines41023Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[centProjection v.debtToStateCents (fun z => z)],
   [centProjection v.otherCreditCents id, day v.claimLastDay]]

def phoneLines41046Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let effective := dateIf true ⟨2020,1,1⟩

  [[ok v.exemptLine],
   [ok x.lifeline],
   [ok x.publicLine],
   [ok x.free],
   [effective]]

def phoneLines41050Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let amount := centProjection v.customerInvoiceCents id

  [[amount],
   [traceIf x.differentSupplier "Each distinct subscribed line of each supplier is chargeable"]]

def phoneLines41052Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.returnDue],
   [ok v.reportRefusal]]

def phoneLines41150Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x

  [[centProjection (v.subscriber.bind (·.surcharges911and988Cents)) Prod.fst],
   [centProjection (v.subscriber.bind (·.surcharges911and988Cents)) Prod.snd]]

def phoneLines41152Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let access := v.emergencyLines.any (· > 0)
  let amount := centProjection v.customerInvoiceCents id
  let part := traceIf x.site.isSome "Definition limited to Part 20"

  [[part],
   [ok access],
   [amount],
   [ok x.informsAndOffersAccess],
   [ok x.competitivelyNeutral]]

def phoneLines41007_1Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let access := v.emergencyLines.any (· > 0)
  let mode (k : SubscriberMode) := ok (access && x.site.any (fun z => z.mode == k))

  [[num v.emergencyLines],
   [mode .land],
   [mode .wireless],
   [mode .broadband]]

def phoneLines41007_2Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let access := v.emergencyLines.any (· > 0)
  let mode (k : SubscriberMode) := ok (access && x.site.any (fun z => z.mode == k))
  let land := x.site.any (fun z => z.mode == .land)
  let part := traceIf x.site.isSome "Definition limited to Part 20"

  [[ok (x.site.any (fun z => land && z.landExchangeHere && z.available911))],
   [mode .land],
   [num (x.site.map (fun z => z.inwardOnly))],
   [num (v.emergencyLines.filter (fun _ => land))],
   [part],
   [ok (x.site.any (fun z => land && z.landExchangeHere && z.available988))]]

def phoneLines41007_3Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let access := v.emergencyLines.any (· > 0)
  let mobile := x.site.any (fun z => z.mode == .wireless)
  let part := traceIf x.site.isSome "Definition limited to Part 20"

  [[ok (x.site.any (fun z => mobile && access && z.available911))],
   [ok (x.site.any (fun z => mobile && access && z.available988))],
   [ok (x.site.any (fun z => mobile && z.prepaid))],
   [num (v.emergencyLines.filter (fun _ => mobile))],
   [part]]

def phoneLines41016_5Rows (x : ServiceBillingFacts) : TradeRows :=
  let v := settleServiceBilling x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let access := v.emergencyLines.any (· > 0)
  let mode (k : SubscriberMode) := ok (access && x.site.any (fun z => z.mode == k))
  let broadband := x.site.any (fun z => z.mode == .broadband)
  let effective := dateIf true ⟨2020,1,1⟩
  let part := traceIf x.site.isSome "Definition limited to Part 20"

  [[ok (x.site.any (fun z => certifiedIPService z))],
   [ok (x.site.any (fun z => z.twoWayRealTimeIP && z.internetBroadband && z.network))],
   [ok (x.site.any (fun z => z.twoWayRealTimeIP))],
   [ok (x.site.any (fun z => z.internetBroadband))],
   [ok (x.site.any (fun z => z.network))],
   [ok (x.site.any (fun z => z.equipment || z.converted || z.fccRequired))],
   [ok (x.site.any (fun z => z.equipment))],
   [ok (x.site.any (fun z => z.converted))],
   [ok (x.site.any (fun z => z.fccRequired))],
   [mode .broadband],
   [num (x.site.map (fun z => z.inwardOnly))],
   [num (v.emergencyLines.filter (fun _ => broadband))],
   [part],
   [effective]]

def phoneLines41019_5Rows (x : ServiceBillingFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let broadIP := x.site.any (fun s => (s.twoWayRealTimeIP || s.realTimeOrTwoWay) && s.internetBroadband)

  [[traceIf broadIP "No voice regulation under this enactment"],
   [ok broadIP],
   [ok (x.site.any (fun z => z.twoWayRealTimeIP || z.realTimeOrTwoWay))],
   [ok (x.site.any (fun z => z.internetBroadband))]]

def phoneSubscriberCalcRule (k : String) (x : ServiceBillingFacts) : Option (Resolution ServiceBillingStatement) := do
  guard (["CA:41003@RTC41003.1994120073","CA:41007@RTC41007.2019544","CA:41009@RTC41009.20195411","CA:41020@RTC41020.202274710","CA:41021@RTC41021.202351120","CA:41022@RTC41022.202274712","CA:41023@RTC41023.202274713","CA:41046@RTC41046.202274720","CA:41050@RTC41050.202274721","CA:41052@RTC41052.202274722","CA:41150@RTC41150.202274737","CA:41152@RTC41152.20081713","CA:41007.1@RTC41007.1.2019545","CA:41007.2@RTC41007.2.202351119","CA:41007.3@RTC41007.3.20227476","CA:41016.5@RTC41016.5.20195413","CA:41019.5@RTC41019.5.2008176"].contains k)
  let r ← applySettleServiceBilling x
  return .onlyWhen true r r

theorem phoneSubscriberCalc_exact (k : String) (x : ServiceBillingFacts) (r : ServiceBillingStatement) :
    resolve (phoneSubscriberCalcRule k) x = some r ↔ permits (phoneSubscriberCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PhoneSubscriberQuestion where
  | phoneLines41003 (facts : ServiceBillingFacts)
  | phoneLines41007 (facts : ServiceBillingFacts)
  | phoneLines41009 (facts : ServiceBillingFacts)
  | phoneLines41020 (facts : ServiceBillingFacts)
  | phoneLines41021 (facts : ServiceBillingFacts)
  | phoneLines41022 (facts : ServiceBillingFacts)
  | phoneLines41023 (facts : ServiceBillingFacts)
  | phoneLines41046 (facts : ServiceBillingFacts)
  | phoneLines41050 (facts : ServiceBillingFacts)
  | phoneLines41052 (facts : ServiceBillingFacts)
  | phoneLines41150 (facts : ServiceBillingFacts)
  | phoneLines41152 (facts : ServiceBillingFacts)
  | phoneLines41007_1 (facts : ServiceBillingFacts)
  | phoneLines41007_2 (facts : ServiceBillingFacts)
  | phoneLines41007_3 (facts : ServiceBillingFacts)
  | phoneLines41016_5 (facts : ServiceBillingFacts)
  | phoneLines41019_5 (facts : ServiceBillingFacts)
  deriving Repr, ToJson, FromJson

def phoneSubscriberPlan : PhoneSubscriberQuestion → Plan TradeEffect
  | .phoneLines41003 x => ⟨"CA:41003@RTC41003.1994120073",phoneLines41003Rows x⟩
  | .phoneLines41007 x => ⟨"CA:41007@RTC41007.2019544",phoneLines41007Rows x⟩
  | .phoneLines41009 x => ⟨"CA:41009@RTC41009.20195411",phoneLines41009Rows x⟩
  | .phoneLines41020 x => ⟨"CA:41020@RTC41020.202274710",phoneLines41020Rows x⟩
  | .phoneLines41021 x => ⟨"CA:41021@RTC41021.202351120",phoneLines41021Rows x⟩
  | .phoneLines41022 x => ⟨"CA:41022@RTC41022.202274712",phoneLines41022Rows x⟩
  | .phoneLines41023 x => ⟨"CA:41023@RTC41023.202274713",phoneLines41023Rows x⟩
  | .phoneLines41046 x => ⟨"CA:41046@RTC41046.202274720",phoneLines41046Rows x⟩
  | .phoneLines41050 x => ⟨"CA:41050@RTC41050.202274721",phoneLines41050Rows x⟩
  | .phoneLines41052 x => ⟨"CA:41052@RTC41052.202274722",phoneLines41052Rows x⟩
  | .phoneLines41150 x => ⟨"CA:41150@RTC41150.202274737",phoneLines41150Rows x⟩
  | .phoneLines41152 x => ⟨"CA:41152@RTC41152.20081713",phoneLines41152Rows x⟩
  | .phoneLines41007_1 x => ⟨"CA:41007.1@RTC41007.1.2019545",phoneLines41007_1Rows x⟩
  | .phoneLines41007_2 x => ⟨"CA:41007.2@RTC41007.2.202351119",phoneLines41007_2Rows x⟩
  | .phoneLines41007_3 x => ⟨"CA:41007.3@RTC41007.3.20227476",phoneLines41007_3Rows x⟩
  | .phoneLines41016_5 x => ⟨"CA:41016.5@RTC41016.5.20195413",phoneLines41016_5Rows x⟩
  | .phoneLines41019_5 x => ⟨"CA:41019.5@RTC41019.5.2008176",phoneLines41019_5Rows x⟩

abbrev phoneSubscriberRule := readPlan phoneSubscriberPlan
theorem phoneSubscriber_cases (k : String) (x : PhoneSubscriberQuestion) (v : Judgments TradeEffect) :
    resolve (phoneSubscriberRule k) x = some v ↔ permits (phoneSubscriberRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
