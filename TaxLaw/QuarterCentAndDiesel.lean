import TaxLaw.StateRetailTaxLayers

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure NovemberReserve where
  amounts : SalesAct.Reserve
  certifiedToAll : Option Date
  overrideDetermination : Option Date
  taxableEvent : RetailLayerEvent
  deriving Repr, ToJson, FromJson
def certifiedByNovember (y : Nat) (signed : Option Date) :=
  signed.any (withinProgram ⟨y,1,1⟩ ⟨y,11,1⟩)
def overrideDetermined (q : NovemberReserve) :=
  q.amounts.yearOfCertificate ≥ 2001 &&
    q.overrideDetermination.any (withinProgram ⟨q.amounts.yearOfCertificate,9,30⟩ ⟨q.amounts.yearOfCertificate,11,1⟩)
def quarterSuspended (q : NovemberReserve) :=
  overrideDetermined q && SalesAct.switchOff q.amounts
def certifiedQuarterRate (q : NovemberReserve) : Option Nat := do
  let r := q.amounts
  if quarterSuspended q then return 0
  guard (certifiedByNovember r.yearOfCertificate q.certifiedToAll)
  let ordinary ← GoodsLaw.certified {r with directorFoundThreePercentExcludingTax := false}
  guard (ordinary.2.2 == 0 || r.yearOfCertificate < 2001 || overrideDetermined q)
  return ordinary.2.2
def quarterReserveRows (src : String) (sale overrideOnly : Bool) (q : NovemberReserve) : Plan RegionalEffect :=
  let r := q.amounts
  let y := r.yearOfCertificate
  let deadline : Date := ⟨y,11,1⟩
  let next : Date := ⟨y+1,1,1⟩
  let certified := certifiedByNovember y q.certifiedToAll && (GoodsLaw.certified r).isSome
  let previous := 25*r.formerBalance > r.formerGeneral
  let current := 25*r.forecastBalanceExcludingQuarterCent > r.forecastGeneral
  let stop := certified && r.operativeThisNov && previous && current
  let rate := certifiedQuarterRate q
  let start := rate == some 2500 && !r.operativeThisNov
  let determined := overrideDetermined q
  let suspended := quarterSuspended q
  let p := q.taxableEvent
  let subject := layerSubject sale p 19910715 true
  let actual := if p.on.year < 1994 then some 2500 else if p.on.year == y+1 then rate else none
  let row := regionalRow
  if overrideOnly then ⟨src,[
    row suspended "Annual quarter-cent override stops this layer despite general reserve rule.",
    row (determined && r.directorFoundThreePercentExcludingTax) "Director finds three-percent reserve excluding quarter-cent revenues.",
    row (determined && r.mayThroughSeptemberActual ≥ r.mayRevisionForecast) "May–September receipts meet or exceed May forecast.",
    dueOn (y ≥ 2001) deadline ++ seek (y ≥ 2001 && !determined) "Verify timely Director determination.",
    startsOn suspended next ++ dueOn suspended ⟨y+1,12,31⟩]⟩
  else ⟨src,[
    rateOn (subject && actual.isSome) (actual.getD 0) p.base ++
      seek (subject && actual.isNone) "Check prior November certificates and quarter-cent status.",
    row (y ≥ 1993) "Certify to Governor, Legislature and Board annually." ++ dueOn (y ≥ 1993) deadline,
    row (certified && previous) "Prior June 30 uncertainty fund exceeds four percent.",
    row (certified && current) "Estimated uncertainty fund excluding designated January-onward receipts exceeds four percent.",
    row (stop && y == 1993) "Initial cessation on January 1, 1994.",
    row stop "Both tests met. Cease next January." ++ startsOn stop next,
    row start "Resume next January." ++ startsOn start next]⟩
def novemberCase (sale annual : Bool) : NovemberReserve :=
  ⟨⟨2024,true,1001,25000,1000,25000,annual,10000,10000⟩,some ⟨2024,11,1⟩,some ⟨2024,11,1⟩,
    layerPurchase sale ⟨2025,2,10⟩⟩
theorem november_thresholds :
    let q := novemberCase true false
    certifiedQuarterRate q = some 2500 ∧
    certifiedQuarterRate {q with amounts := {q.amounts with forecastBalanceExcludingQuarterCent := 1001}} = some 0 ∧
    certifiedQuarterRate (novemberCase true true) = some 0 ∧
    certifiedQuarterRate {q with overrideDetermination := some ⟨2024,11,2⟩} = none := by decide +kernel

structure DieselCharge where
  lot : RetailTransactionsLaw.DieselLot
  changedUseDay : Option Date
  earlierFarmImplementation : Option Date
  estimatedQuarterNetAt175 : Nat
  estimatedQuarterNetAt4 : Nat
  deriving Repr, ToJson, FromJson
def dieselRailCents (q : DieselCharge) : Rat := (q.estimatedQuarterNetAt4 : Rat)/8
def dieselTransitCents (q : DieselCharge) : Rat :=
  q.estimatedQuarterNetAt175 + q.estimatedQuarterNetAt4 - dieselRailCents q
def dieselUseRecapture (q : DieselCharge) : Option Nat := do
  guard (RetailTransactionsLaw.certificateEffect q.lot).purchaserAsRetailerWithInterestAtTaxableUse
  let d ← q.changedUseDay
  guard (d.valid && d.stamp ≥ max q.lot.date.stamp 20170428)
  return SalesAct.dieselRate d
def dieselTaxRows (src : String) (q : DieselCharge) : Plan RegionalEffect :=
  let x := q.lot
  let p := x.facts
  let cert := RetailTransactionsLaw.certificateEffect x
  let back := dieselUseRecapture q
  let farmStart := q.earlierFarmImplementation.getD ⟨2001,9,1⟩
  let confirmed := withinProgram ⟨2001,8,7⟩ ⟨2001,9,1⟩ farmStart
  let farm := x.date.valid && RetailTransactionsLaw.agriculturalRelief x &&
    (x.date.stamp ≥ 20010901 || (confirmed && x.date.stamp ≥ farmStart.stamp))
  let post := RetailTransactionsLaw.postSB1 (src == "6051.8") x
  let charged := post && !RetailTransactionsLaw.excusedDiesel x
  let uplift := x.date.stamp ≥ 20171101
  let row := regionalRow
  match src with
  | "6357.1" => ⟨src,[
    row farm "Qualifying diesel exempt from covered components of sale and use tax." ++ dueOn true ⟨2001,9,1⟩ ++
      seek (x.date.stamp < 20010901 && x.date.stamp ≥ 20010807 && (!confirmed || q.earlierFarmImplementation.isNone))
        "Verify original implementation on or after enactment and by September 1, 2001.",
    row (x.purpose == .farm263A || x.purpose == .deliverFarmProduct) "Farming business or farm product delivery to market.",
    row farm "Two groups of taxes preserved.",
    row farm "Retain Bradley-Burns and district taxes.",
    row farm "Retain §§6051.2, 6201.2 and Article XIII §35."]⟩
  | "6357.3" => ⟨src,[
    row cert.supplementalExemption "Exempt from §§6051.8 and 6201.8.",
    row (p.exemptPart31 && !p.backup60058 && !p.payment60108) "Part 31 exemption without backup tax or §60108 payment.",
    row p.payment60502_2 "Section 60502.2 payment category.",
    row (!p.suppliedCompleteCertificate) "No §6357.3 exemption without completed certificate to seller.",
    row cert.purchaserAsRetailerWithInterestAtTaxableUse "Buyer owes sales tax as retailer plus interest upon changed use, based on original price." ++
      rateOn back.isSome (back.getD 0) cert.deemedReceiptsCents ++
      seek (cert.purchaserAsRetailerWithInterestAtTaxableUse && back.isNone) "Verify taxable use date and pre-SB1 rate if applicable."]⟩
  | _ => ⟨src,[
    rateOn charged 17500 x.priceCents ++ seek (!x.date.valid || x.date.stamp < 20170428) "Check versions preceding SB 1.",
    rateOn (charged && uplift) 40000 x.priceCents,
    row post "Board estimates receipts net of refunds with Finance concurrence. Quarterly transfer to Public Transportation Account under §99312.1." ++
      measured post (dieselTransitCents q),
    row (post && q.estimatedQuarterNetAt4 > 0) "Quarterly §99312.3 transfer of one eighth of uplift to intercity and commuter rail." ++
      measured post (dieselRailCents q)]⟩
def dieselChargeCase (sale : Bool) : DieselCharge :=
  ⟨RetailTransactionsLaw.cropDiesel sale .other,none,none,175000,400000⟩
def dieselChangeCase : DieselCharge :=
  ⟨{RetailTransactionsLaw.reimbursedDiesel with date := ⟨2017,10,25⟩},some ⟨2017,11,1⟩,none,175000,400000⟩
theorem diesel_rate_at_change :
    dieselUseRecapture dieselChangeCase = some 57500 ∧
    dieselUseRecapture {dieselChangeCase with changedUseDay := some ⟨2017,10,31⟩} = some 17500 ∧
    dieselRailCents dieselChangeCase = 50000 ∧ dieselTransitCents dieselChangeCase = 525000 := by decide +kernel
end TaxLaw.StateProcedureLaw
