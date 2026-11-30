import TaxLaw.ManufacturedHomeValues
import TaxLaw.RevenueNotDouble
import TaxLaw.DieselAtRetail

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

/-- Exact pre-rounding amounts. For sales, on is the date of retail sale
    and base is gross receipts. For use, on is taxable use and base is price. -/
def rateOn (subject : Bool) (ratePPM base : Nat) : List (Norm RegionalEffect) :=
  [clause subject False (.percent ratePPM 10000)] ++ measured subject ((ratePPM : Rat) * base / 1000000)
structure RetailLayerEvent where
  tangible : Bool
  saleAtRetailInCA : Bool
  boughtFromRetailerForUseInCA : Bool
  storedUsedOrConsumedInCA : Bool
  bought : Date
  on : Date
  base : Nat
  deriving Repr, ToJson, FromJson
def layerSubject (sale : Bool) (p : RetailLayerEvent) (start : Nat) (restrictPurchase : Bool) :=
  p.tangible && p.on.valid && start ≤ p.on.stamp &&
  (if sale then p.saleAtRetailInCA else p.boughtFromRetailerForUseInCA && p.storedUsedOrConsumedInCA &&
    p.bought.valid && p.bought.stamp ≤ p.on.stamp && (!restrictPurchase || p.bought.stamp ≥ start))
def layerPurchase (sale : Bool) (on : Date) : RetailLayerEvent :=
  ⟨true,sale,!sale,!sale,on,on,160000⟩
def temporaryLayerRows (src : String) (sale : Bool) (p : RetailLayerEvent) : Plan RegionalEffect :=
  let yes := layerSubject sale p 19891201 true && SalesAct.temporary5 p.on
  ⟨src,[regionalRow yes "Substitute five percent base rate." ++ rateOn yes 50000 p.base,
    startsOn true ⟨1989,12,1⟩ ++ dueOn true ⟨1990,12,31⟩,
    regionalRow (layerSubject sale p 19910101 false) "Return to ordinary base rate."]⟩
def bridgeLayerRows (src : String) (q : RetailLayerEvent × Bool) : Plan RegionalEffect :=
  let (p,notified99040) := q
  let yes := layerSubject false p 20090401 false && SalesAct.recession p.on notified99040
  ⟨src,[rateOn yes 10000 p.base,
    regionalRow true "Extra use tax ceases on the following date." ++
      startsOn true ⟨if notified99040 then 2012 else 2011,7,1⟩]⟩

structure StateEarmark where
  transaction : Date
  receiptsNetOfRefundsAt10625PPM : Nat
  otherTaxDepositsByEnactment : List (Date × Nat)
  directorFound2011FundExcess : Bool
  deriving Repr, ToJson, FromJson
def otherEarmarkTaxes (p : StateEarmark) :=
  ((p.otherTaxDepositsByEnactment.filter (fun r => 20110701 < r.1.stamp)).map Prod.snd).sum
def stateEarmark (p : StateEarmark) : Option (Option Nat) := do
  guard (p.otherTaxDepositsByEnactment.all (fun r => r.1.valid))
  GoodsLaw.earmark ⟨p.transaction,p.directorFound2011FundExcess,none,p.receiptsNetOfRefundsAt10625PPM,otherEarmarkTaxes p⟩
def stateEarmarkRows (src : String) (p : StateEarmark) : Plan RegionalEffect :=
  let result := stateEarmark p
  let amount := result.getD none
  ⟨src,[regionalRow result.isSome "Local Revenue Fund 2011 public safety earmark from existing base tax net of refunds." ++
      [clause result.isSome False (.percent 10625 10000)] ++ regionalAmount amount.isSome (amount.getD 0) ++
      seek result.isNone "Verify dates and Fund 2011 deposits.",
    regionalRow amount.isSome "Reduce deposit by proceeds of taxes or increases enacted after July 1, 2011 and deposited in this fund." ++
      regionalAmount amount.isSome (min (otherEarmarkTaxes p) p.receiptsNetOfRefundsAt10625PPM),
    regionalRow (result.isSome && amount.isNone) "2011–2016 allocation requirement satisfied. No adjustment."]⟩
def earmarkedDeposit : StateEarmark := ⟨⟨2016,7,1⟩,40000,[(⟨2011,7,1⟩,600),(⟨2011,7,2⟩,5500)],true⟩

structure LocalFundEvent where
  tax : RetailLayerEvent
  directorFoundLocalFundExcess : Bool
  financeNoticeToBoard : Option Date
  finalCaliforniaSupremeOrAppellateJudgment : Bool
  generalFundXIIIB : Bool
  allocatedLocalProceeds : Bool
  deriving Repr, ToJson, FromJson
def adverseFundNotice (p : LocalFundEvent) :=
  p.financeNoticeToBoard.filter (fun _ =>
    p.finalCaliforniaSupremeOrAppellateJudgment && (p.generalFundXIIIB || p.allocatedLocalProceeds))
def localSalesFund (p : LocalFundEvent) : SalesAct.RevenueFund :=
  ⟨p.tax.on,p.directorFoundLocalFundExcess,adverseFundNotice p,0,0⟩
def additionalHalf (sale : Bool) (p : LocalFundEvent) :=
  layerSubject sale p.tax 19910715 true && (adverseFundNotice p).all Date.valid && SalesAct.realignment (localSalesFund p)
def halfPercentRows (src : String) (sale : Bool) (p : LocalFundEvent) : Plan RegionalEffect :=
  let plus := additionalHalf sale p
  let noAdjustment := SalesAct.freezeAllocation (localSalesFund p)
  let ends := ((adverseFundNotice p).filter Date.valid).map SalesAct.nextQuarter
  let row := regionalRow
  ⟨src,[rateOn plus 5000 p.tax.base,
    row plus "All receipts go to the Welfare and Institutions Code §17600 Local Revenue Fund.",
    row ends.isSome "Ceases the quarter after Finance gives the Board notice." ++
      startsOn ends.isSome (ends.getD p.tax.on) ++ seek (!(adverseFundNotice p).all Date.valid) "Check notice date.",
    row (p.finalCaliforniaSupremeOrAppellateJudgment && p.generalFundXIIIB) "Article XVI §8(b) General Fund proceeds.",
    row (p.finalCaliforniaSupremeOrAppellateJudgment && p.allocatedLocalProceeds) "Article XVI §8(b) allocated local proceeds.",
    row (p.tax.on.valid && noAdjustment) "Excess credited for historical period satisfies deposit. No adjustment."]⟩
def realignmentCharge (sale : Bool) : LocalFundEvent :=
  ⟨layerPurchase sale ⟨2025,9,30⟩,false,none,false,false,false⟩

structure RecoveryEvent where
  tax : RetailLayerEvent
  flight : Option SalesAct.Flight
  notice99006 : Option Date
  deriving Repr, ToJson, FromJson
def recoveryEnd (d : Date) := SalesAct.nextQuarter (plusDays 90 d)
def recoveryTaxRows (src : String) (sale : Bool) (p : RecoveryEvent) : Plan RegionalEffect :=
  let confirmed := p.notice99006.all (fun d => d.valid && (recoveryEnd d).stamp == 20160101)
  let added := confirmed && layerSubject sale p.tax 20040701 false &&
    p.tax.on.stamp < 20160101 && !p.flight.any SalesAct.air
  ⟨src,[rateOn added 2500 p.tax.base,
    regionalRow added "Deposit net receipts in Fiscal Recovery Fund.",
    regionalRow added "Exclude from specified Article XIIIB proceeds for Article XVI §8 and Education Code §41202.",
    startsOn true ⟨2004,7,1⟩ ++ dueOn true ⟨2015,12,31⟩ ++
      seek (!confirmed) "Notice implies date inconsistent with recorded cessation. First quarter strictly more than 90 days later."]⟩
def preRecoveryEnd (sale : Bool) : RecoveryEvent := ⟨layerPurchase sale ⟨2015,12,31⟩,none,none⟩
theorem local_funds_and_recovery_cutoffs :
    stateEarmark earmarkedDeposit = some (some 34500) ∧
    stateEarmark {earmarkedDeposit with transaction := ⟨2016,6,30⟩} = some none ∧
    recoveryEnd ⟨2015,10,2⟩ = ⟨2016,1,1⟩ ∧ recoveryEnd ⟨2015,10,3⟩ = ⟨2016,4,1⟩ := by decide +kernel
theorem half_tax_purchase_and_notice :
    let t := {realignmentCharge false with
      financeNoticeToBoard := some ⟨2025,8,1⟩,
      finalCaliforniaSupremeOrAppellateJudgment := true, generalFundXIIIB := true}
    additionalHalf false t ∧ !additionalHalf false {t with tax := {t.tax with on := ⟨2025,10,1⟩}} ∧
    !additionalHalf false {t with tax := {t.tax with bought := ⟨1991,7,14⟩}} := by decide +kernel
end TaxLaw.StateProcedureLaw
