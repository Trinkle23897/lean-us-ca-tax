import TaxLaw.RetailAccounts
namespace TaxLaw.Shops
open SourceReading Lean
structure Cooperative where
  producerOrConsumerMutualLawfulGroup : Bool
  usedForWelfareOrDistributedProportionately : Bool
  interestBP : Nat
  entire : Nat
  costEmbedded : Nat
  initialOrPeriodicFee : Nat
  monthlyLaborInLieuOrPart : Nat
def cooperative (p : Cooperative) :=
  p.producerOrConsumerMutualLawfulGroup && p.usedForWelfareOrDistributedProportionately && p.interestBP ≤ 500
def exemptFee (p : Cooperative) := min (p.entire-p.costEmbedded) (p.initialOrPeriodicFee+p.monthlyLaborInLieuOrPart)
def coopBasis := direct cooperative (fun x => x.entire-exemptFee x)
def membershipPrice : Article "CA:6011.1" := ⟨coopBasis⟩
def membershipSale : Article "CA:6012.1" := ⟨coopBasis⟩
theorem keep_cost (p : Cooperative) (valid : p.costEmbedded ≤ p.entire) :
    p.costEmbedded ≤ p.entire-exemptFee p := by unfold exemptFee; omega

structure Cancellation where
  on : Date
  usedVehicle11713_21or1784_43 : Bool
  priceReturned : Nat
  optionPrice : Nat
  restockingFee : Nat
def cancelled (afterChange : Bool) :=
  direct (fun q : Cancellation => q.usedVehicle11713_21or1784_43 && q.on.valid &&
           decide (q.on.stamp ≥ 20261001) == afterChange)
    (fun q => q.priceReturned + if afterChange then q.restockingFee else q.optionPrice)
def optionReturned : Article "CA:6012.3" := ⟨cancelled false⟩
def restockedVehicle : Article "CA:6012.3" := ⟨cancelled true⟩
def carrierSaved : Article "CA:6012.5" :=
  ⟨direct (fun p : Bool => p) (fun _ => "price and receipts definitions preserve the qualifying common-carrier exemption")⟩

structure AccountOrder where
  figures : Figures
  date : Date
  area : California.Sales.Location
  sale : Bool
  deriving Repr, ToJson, FromJson
structure CashInvoice where
  basis : FiguresTax
  tax : California.Sales.Receipt
  deriving DecidableEq, Repr, ToJson
def invoice (p : AccountOrder) : Except String CashInvoice := do
  if !validAccount p.figures then
    throw "Resolve amounts, returns, separate reasonable price, certificate, prepayment and duplicate expenses."
  let b := accounts p.figures
  let r ← California.Sales.compute ⟨p.date,p.area,if p.sale then .retailSale else .taxableUse,
                            if p.sale then b.receiptsCents else b.salesPriceCents,.ordinary,0⟩
  return ⟨b,r⟩
def rightsPrice (quoted comparable : Option Nat) : AccountOrder :=
  let r := Royalties.mk true quoted comparable 350000 50000 5000000
  ⟨⟨{money := 0},some r,[],0,false,0,none,0,false,true⟩,
    ⟨2025,8,1⟩,.verifiedCity "Los Angeles" "Los Angeles",true⟩
def returnedUnit (more : Bool) : AccountOrder :=
  let v := rightsPrice none none
  let p := Returned.mk 100000 90000 10000 (some (if more then 100001 else 100000))
  {v with figures := {v.figures with ordinary := {money := 100000}, rights := none, returned := some p}}
def unusedStock (held : Bool) : AccountOrder :=
  let v := rightsPrice none none
  {v with figures := {v.figures with
    ordinary := {money := 100000},rights := none,costPreviouslyTaxedForNonResale := 40000,
    noPriorUseOtherThanStockDemonstrationOrDisplayAndElected := held}}
end TaxLaw.Shops
