import TaxLaw.MarketEntries
import TaxLaw.FuelRecoveries
import TaxLaw.IssueDiscount
import TaxLaw.FiniteTaxReference

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
inductive ExciseDisposition where
  | refund | adjustment | returnArticle | exemptUse | manufactured | componentFuel | tireWith | installmentReturned | heavyPart | exportedMistake
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ReliefUse where
  | none | export | vessel | publicBody | education | blood | tire4221 | specialFuel | taxableArticle | bus
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ItemTax where
  | general31 | general32 | use4041 | sale4041 | heavy4051 | car4064 | tire | gas | diesel | otherFuel | coal | vaccine | CD32
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Claimant6416 where
  | payer | dealer | vendor | cardholder | issuer | subsequent | exporter
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SequenceMethod where
  | none | fifo | lifo | authorized
  deriving Repr, DecidableEq, ToJson, FromJson
structure DealerStock where
  qualifiedStock : Bool
  dealerTitle : Bool
  unusedForSale : Bool
  barredFuel : Bool
  inventory : Bool
  requested : Date
  resolution : Date
  filed : Date
  prior : Nat
  current : Nat
  deriving Repr, ToJson, FromJson

structure ServiceRecovery where
  collected : Nat
  due : Nat
  laterTax : Nat
  proper : Bool
  overpaidByCollector : Bool
  repaid : Bool
  consent : Bool
  creditLater : Bool
  refundOriginal : Bool
  deriving Repr, ToJson, FromJson

structure WagerPaid where
  paid : Nat
  excess : Nat
  original : Nat
  transferred : Nat
  liableSecond : Bool
  transferredToClaimant : Bool
  noShift : Bool
  repaid : Bool
  consent : Bool
  originalSatisfied : Bool
  deriving Repr, ToJson, FromJson

structure CommodityRefund where
  amount : Nat
  covered51or52 : Bool
  correspondingImport : Bool
  penalties : Bool
  errorClaim : Bool
  drawback : Bool
  statutoryReturn : Bool
  noShift : Bool
  noAgreement : Bool
  sold : Bool
  bindingPromiseWithSecurity : Bool
  unconditionallyRepaid : Bool
  furnished : Bool
  writtenConsent : Bool
  ownerBoreOrRepaid : Bool
  timelyByPayer : Bool
  deriving Repr, ToJson, FromJson

def recognizedFinding (r : SourceReading.Decision Bool) :=
  match r with | .effect t => t | _ => false
def stockRefund (x : DealerStock) : Nat :=
  let h := x.inventory && x.dealerTitle && x.qualifiedStock && x.unusedForSale
  let q : SpecialExcise.Stock := ⟨h,x.prior,x.current,x.barredFuel,x.requested,x.resolution,x.filed⟩
  if !x.filed.valid || x.filed.stamp < 20281001 || !x.requested.valid || !x.resolution.valid then 0 else
  match (SpecialExcise.floorStock.rule.run ⟨some true,q⟩ : SourceReading.Decision Nat) with
  | .effect n => n
  | _ => 0
def repayServices (x : ServiceRecovery) :=
  recognizedFinding (SpecialExcise.burdenPassed.rule.run ⟨some true,(x.overpaidByCollector,x.repaid,x.consent)⟩)
def laidOffTax (x : WagerPaid) :=
  x.liableSecond && x.original > 0 && x.transferred > 0 && x.transferred ≤ x.original
def ordinaryWagerRefund (x : WagerPaid) :=
  recognizedFinding (SpecialExcise.wagerRepayment.rule.run
    ⟨some true,(false,x.noShift || x.repaid || x.consent,x.transferredToClaimant,x.originalSatisfied)⟩)
def wagerReturn (x : WagerPaid) :=
  if laidOffTax x then Markets.scaled x.paid x.transferred x.original
  else if ordinaryWagerRefund x then min x.paid x.excess else 0
def requireCommodityProof (x : CommodityRefund) :=
  (x.covered51or52 || x.correspondingImport) && x.errorClaim && !x.drawback && !x.statutoryReturn
def commodityAtOwnCost (x : CommodityRefund) :=
  x.noShift && x.noAgreement && (x.sold || x.bindingPromiseWithSecurity)
def commodityProof (x : CommodityRefund) :=
  x.timelyByPayer && recognizedFinding (SpecialExcise.burdenProof.rule.run
    ⟨some true,(commodityAtOwnCost x,x.unconditionallyRepaid,x.furnished,x.writtenConsent,x.ownerBoreOrRepaid)⟩)
structure ProductRepayment where
  reason : ExciseDisposition
  item : ItemTax
  consumer : ReliefUse
  claimant : Claimant6416
  taxPaid : Nat
  factsAndLimitations : Bool := false
  unused : Bool := false
  dealerDay15AndTimely : Bool := false
  withheldOrIncluded : Bool := true
  buyerPaidBack : Bool := false
  buyerConsent : Bool := false
  vendorPaidOrPromised : Bool := false
  vendorConsent : Bool := false
  registered : Bool := false
  buyWithCard : Bool := false
  issuerArranged : Bool := false
  issuerProofFailed : Bool := false
  currentCertification : Bool := false
  permittedVaccineExport : Bool := false
  special4223 : Bool := false
  warranty : Bool := false
  payerWaived : Bool := false
  section4081e : Bool := false
  fifo : SequenceMethod := .none
  claimed : Nat := 0
  originalPrice : Nat := 0
  priceCut : Nat := 0
  laterCredit : Nat := 0
  deriving Repr,ToJson,FromJson
def publicGasoline (x : ProductRepayment) :=
  x.reason == .exemptUse && x.item == .gas && (x.consumer == .publicBody || x.consumer == .education)
def distributorStatus (x : ProductRepayment) :=
  if x.buyWithCard then
    x.claimant == .issuer && x.registered && !x.issuerProofFailed &&
      (!x.withheldOrIncluded || x.buyerConsent) &&
      (x.vendorPaidOrPromised || x.vendorConsent || x.issuerArranged)
  else x.claimant == .vendor && x.registered
def purchaserAlternative (x : ProductRepayment) :=
  publicGasoline x && x.buyWithCard && x.issuerProofFailed && x.claimant == .cardholder
def passOnException (x : ProductRepayment) :=
  x.item == .use4041 ||
    [ExciseDisposition.adjustment,.returnArticle,.manufactured,.tireWith,.installmentReturned,.heavyPart].contains x.reason
def makerBurden (x : ProductRepayment) :=
  if publicGasoline x && x.buyWithCard then distributorStatus x else
  recognizedFinding (SpecialExcise.makerRefund.rule.run
    ⟨some true,(passOnException x,!x.withheldOrIncluded,x.buyerPaidBack,
      x.reason == .exemptUse && (x.vendorPaidOrPromised || x.vendorConsent),x.buyerConsent)⟩)
def grossExciseRelief (x : ProductRepayment) : Bool :=
  ![ItemTax.diesel,.coal,.general31,.heavy4051].contains x.item &&
   (!publicGasoline x || distributorStatus x) &&
   match x.consumer with
   | .export => x.item != .vaccine || x.permittedVaccineExport
   | .vessel => x.item != .vaccine
   | .publicBody | .education => x.item != .car4064 && x.item != .vaccine
   | .blood => ![ItemTax.car4064,.vaccine,.CD32].contains x.item
   | .tire4221 => x.item == .tire
   | .specialFuel => x.item == .gas
   | _ => false
def productUseRefund (x : ProductRepayment) : Bool :=
  match x.reason with
  | .adjustment | .returnArticle =>
      !(x.item == .tire && x.warranty) && (!x.special4223 || x.reason == .returnArticle)
  | .exemptUse => x.unused && grossExciseRelief x
  | .tireWith => x.unused && x.item == .tire &&
      [ReliefUse.bus,.export,.vessel,.publicBody,.education,.blood].contains x.consumer
  | .manufactured => x.unused && (x.consumer == .taxableArticle || x.consumer == .bus) &&
      ![ItemTax.gas,.diesel,.otherFuel,.general31,.heavy4051,.use4041,.sale4041].contains x.item
  | .componentFuel => x.unused && [ItemTax.gas,.diesel,.otherFuel].contains x.item
  | .heavyPart => x.unused && x.item == .heavy4051 && x.consumer == .taxableArticle
  | .exportedMistake => x.payerWaived && x.claimant == .exporter && x.consumer == .export
  | .installmentReturned | .refund => true
def claimedProductAmount (x : ProductRepayment) :=
  if !x.factsAndLimitations || !productUseRefund x ||
     (!makerBurden x && x.reason != .exportedMistake) ||
     (x.claimant == .dealer && !x.dealerDay15AndTimely) then 0
  else if x.reason == .adjustment || x.reason == .returnArticle then
    if x.originalPrice == 0 then 0 else Markets.scaled x.taxPaid (min x.priceCut x.originalPrice) x.originalPrice
  else min x.claimed x.taxPaid
def energyReturn : ProductRepayment :=
  {item := .gas,reason := .exemptUse,consumer := .education,claimant := .vendor,registered := true,
   claimed := 50000,taxPaid := 51000,unused := true, factsAndLimitations := true, buyerConsent := true}
inductive ExciseAllowance where
  | amount (refund credit customer : Nat)
  | shift (refund credit : Nat) (checkBuyerClaim : Bool)
  | commodity (extraProof pass : Bool) (eligibleHere : Option Nat)
  | ref (source : String)
  deriving Repr,DecidableEq,ToJson

def stockDeclineValue (x : DealerStock) : ExciseAllowance :=
  .amount (stockRefund x) 0 0

def serviceOverpaidValue (x : ServiceRecovery) : ExciseAllowance :=
  let over := x.collected-x.due
  let amount := if repayServices x then over else 0
  let credit := if x.creditLater then min amount x.laterTax else 0
  .amount (amount-credit) credit (if x.proper && !x.repaid then over else 0)

def salesArticleClaimsValue (x : ProductRepayment) : ExciseAllowance :=
  let n := claimedProductAmount x
  let c := if x.section4081e then 0 else min n x.laterCredit
  .shift (n-c) c (purchaserAlternative x)

def taxOnWagerReturnValue (x : WagerPaid) : ExciseAllowance :=
  .amount (wagerReturn x) 0 0

def refundAuthoritiesValue (x : Fin 10) : ExciseAllowance :=
  .ref (["subchapter B of chapter 66","905(c)","547","7486","chapter 69","chapter 70","3727 of title 31 , United States Code","3728 of title 31 , United States Code","subtitle E","860"][x.val]?.getD "")

def commodityBurdenValue (x : CommodityRefund) : ExciseAllowance :=
  let a := requireCommodityProof x
  .commodity a (commodityProof x) (if a then some (if commodityProof x then x.amount else 0) else none)

theorem excluded_diesel_and_unregistered_vendor :
    claimedProductAmount energyReturn = 50000 ∧
    claimedProductAmount {energyReturn with item := .diesel} = 0 ∧
    claimedProductAmount {energyReturn with registered := false} = 0 := by decide +kernel
theorem transferred_wager_ratio :
    wagerReturn ⟨1250,0,500000,100000,true,false,false,false,false,false⟩ = 250 := by decide +kernel
def stockDeclineRows (x : DealerStock) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  List.flatten
    [[[pay true (stockRefund x)]],
     List.replicate 3 [ok x.dealerTitle],
     [[ok x.inventory],
      [ok x.qualifiedStock]]]

def serviceOverpaidRows (x : ServiceRecovery) : TradeRows :=
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let n := x.collected-x.due

  [[pay (repayServices x) n],
   [pay (repayServices x && x.creditLater) (min n x.laterTax)],
   [pay (x.proper && !x.repaid) n],
   [pay x.refundOriginal x.collected]]

def salesArticleClaimsRows (x : ProductRepayment) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let a := claimedProductAmount x
  let t := x.reason
  let b := t == .exemptUse
  let v := publicGasoline x
  let z := v && x.buyWithCard
  let h := t == .tireWith
  let use (q : ReliefUse) := pay (b && x.consumer == q) a

  List.flatten
    [[[ok (makerBurden x)],
      [ok (!x.withheldOrIncluded)],
      [ok x.buyerPaidBack],
      [ok b],
      [ok (b && x.vendorPaidOrPromised)],
      [ok (b && x.vendorConsent)],
      [ok x.buyerConsent],
      [ok (passOnException x)],
      [ok (x.item == .use4041)],
      [ok (passOnException x)],
      [ok x.dealerDay15AndTimely],
      [ok (v && !x.buyWithCard && distributorStatus x)],
      [ok (z && distributorStatus x)],
      [ok (z && x.registered)],
      [ok (z && (!x.withheldOrIncluded || x.buyerConsent))],
      [ok (z && !x.withheldOrIncluded)],
      [ok (z && x.buyerConsent)],
      [ok (z && (x.vendorPaidOrPromised || x.vendorConsent || x.issuerArranged))],
      [ok (z && x.vendorPaidOrPromised)],
      [ok (z && x.vendorConsent)],
      [ok (z && x.issuerArranged)],
      [ok (purchaserAlternative x)],
      [ok (v && x.currentCertification)],
      [pay true a],
      [pay (t == .adjustment || t == .returnArticle) a],
      [pay x.special4223 a],
      [ok (x.item == .tire && x.warranty)],
      [pay b a],
      [use .export],
      [use .vessel],
      [use .publicBody],
      [use .education],
      [use .blood],
      [use .tire4221],
      [use .specialFuel],
      [ok (b && !grossExciseRelief x)],
      [pay (t == .manufactured || t == .componentFuel) a],
      [pay (t == .manufactured) a],
      [pay (t == .manufactured && x.consumer == .taxableArticle) a],
      [pay (t == .manufactured && x.consumer == .bus) a],
      [pay (t == .manufactured) a],
      [pay (t == .componentFuel) a]],
     List.replicate 3 [pay h a],
     [[pay (h && x.consumer == .bus) a],
      [pay (h && x.consumer != .bus && x.consumer != .blood) a],
      [pay (h && x.consumer == .blood) a]],
     List.replicate 5 [pay (t == .installmentReturned) a],
     List.replicate 4 [pay (t == .heavyPart) a],
     [[ok x.unused],
      [pay (t == .exportedMistake) a],
      [pay (!x.section4081e) (min x.laterCredit a)],
      [ok (x.fifo != .none)],
      [ok (x.fifo == .fifo)],
      [ok (x.fifo == .lifo)],
      [ok (x.fifo == .authorized)],
      [ok x.factsAndLimitations]]]

def taxOnWagerReturnRows (x : WagerPaid) : TradeRows :=
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay (ordinaryWagerRefund x && !laidOffTax x) (wagerReturn x)],
   [pay (laidOffTax x) (wagerReturn x)]]

def refundAuthoritiesRows (x : Fin 10) : TradeRows :=


  [[checkIf (x.val == 0) "subchapter B of chapter 66"],
   [checkIf (x.val == 1) "905(c)"],
   [checkIf (x.val == 2) "547"],
   [checkIf (x.val == 3) "7486"],
   [checkIf (x.val == 4) "chapter 69"],
   [checkIf (x.val == 5) "chapter 70"],
   [checkIf (x.val == 6) "3727 of title 31 , United States Code"],
   [checkIf (x.val == 7) "3728 of title 31 , United States Code"],
   [checkIf (x.val == 8) "subtitle E"],
   [checkIf (x.val == 9) "860"]]

def commodityBurdenRows (x : CommodityRefund) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let a := requireCommodityProof x

  [[pay (a && commodityProof x) x.amount],
   [ok (a && commodityAtOwnCost x)],
   [ok (a && x.unconditionallyRepaid)],
   [ok (a && x.furnished && x.writtenConsent && x.ownerBoreOrRepaid)],
   [ok (a && x.timelyByPayer)],
   [ok a],
   [ok x.drawback],
   [ok x.statutoryReturn],
   [ok (x.covered51or52 || x.correspondingImport)],
   [ok (x.covered51or52 || x.correspondingImport)],
   [ok x.covered51or52],
   [ok x.correspondingImport],
   [ok x.penalties],
   [ok (a && commodityAtOwnCost x)],
   [ok x.noShift],
   [ok x.noAgreement],
   [ok (x.sold || x.bindingPromiseWithSecurity)]]

inductive ConsumerRefundsQuestion where
  | stockDecline (facts : DealerStock)
  | serviceOverpaid (facts : ServiceRecovery)
  | salesArticleClaims (facts : ProductRepayment)
  | taxOnWagerReturn (facts : WagerPaid)
  | refundAuthorities (facts : Fin 10)
  | commodityBurden (facts : CommodityRefund)
  deriving Repr, ToJson, FromJson

def consumerRefundsPlan : ConsumerRefundsQuestion → Plan TradeEffect
  | .stockDecline x => ⟨"US:6412",stockDeclineRows x⟩
  | .serviceOverpaid x => ⟨"US:6415",serviceOverpaidRows x⟩
  | .salesArticleClaims x => ⟨"US:6416",salesArticleClaimsRows x⟩
  | .taxOnWagerReturn x => ⟨"US:6419",taxOnWagerReturnRows x⟩
  | .refundAuthorities x => ⟨"US:6422",refundAuthoritiesRows x⟩
  | .commodityBurden x => ⟨"US:6423",commodityBurdenRows x⟩

abbrev consumerRefundsRule := readPlan consumerRefundsPlan
theorem consumerRefunds_cases (k : String) (x : ConsumerRefundsQuestion) (v : Judgments TradeEffect) :
    resolve (consumerRefundsRule k) x = some v ↔ permits (consumerRefundsRule k) x v :=
  prescribed_effect _ _ _

def consumerRefundsAnswer (x : ConsumerRefundsQuestion) :=
  some (match x with
    | .stockDecline q => stockDeclineValue q
    | .serviceOverpaid q => serviceOverpaidValue q
    | .salesArticleClaims q => salesArticleClaimsValue q
    | .taxOnWagerReturn q => taxOnWagerReturnValue q
    | .refundAuthorities q => refundAuthoritiesValue q
    | .commodityBurden q => commodityBurdenValue q)

def consumerRefundsCalcRule (k : String) (x : ConsumerRefundsQuestion) : Option (Resolution ExciseAllowance) := do
  let ok : Bool := match x with
    | .stockDecline _ => k == "US:6412"
    | .serviceOverpaid _ => k == "US:6415"
    | .salesArticleClaims _ => k == "US:6416"
    | .taxOnWagerReturn _ => k == "US:6419"
    | .refundAuthorities _ => k == "US:6422"
    | .commodityBurden _ => k == "US:6423"
  guard ok
  let r ← consumerRefundsAnswer x
  return .onlyWhen true r r

theorem consumerRefundsCalc_exact (k : String) (x : ConsumerRefundsQuestion) (r : ExciseAllowance) :
    resolve (consumerRefundsCalcRule k) x = some r ↔ permits (consumerRefundsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
