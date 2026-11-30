import TaxLaw.MarketEntries
import TaxLaw.ShippingTaxes

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive OzoneClass where
  | cfc11 | cfc12 | cfc113 | cfc114 | cfc115 | halon1211 | halon1301 | halon2402
  | carbonTetrachloride | methylChloroform | cfc13 | cfc111 | cfc112
  | cfc211 | cfc212 | cfc213 | cfc214 | cfc215 | cfc216 | cfc217
  deriving Repr, DecidableEq, ToJson, FromJson
def ozoneTenths : OzoneClass → Nat
  | .cfc113 => 8
  | .cfc115 => 6
  | .halon1211 => 30
  | .halon1301 => 100
  | .halon2402 => 60
  | .carbonTetrachloride => 11
  | .methylChloroform => 1
  | _ => 10
def historicalExportYear (k : OzoneClass) : Nat :=
  if [.cfc11,.cfc12,.cfc113,.cfc114,.cfc115,.halon1211,.halon1301,.halon2402].contains k
    then 1986 else 1989

inductive OzoneEvent where
  | disposition | importedProduct | januaryInventory | outside
  deriving Repr, DecidableEq, ToJson, FromJson
structure OzoneSale where
  year : Nat
  chemical : OzoneClass
  event : OzoneEvent
  usProductionOrEntry : Bool
  milliPounds : Nat
  noRegulatedProductTax : Bool := false
  approvedValueMethodDollars? : Option Nat := none
  recoveredRecycledInUS : Bool := false
  entirelyConsumedInProduction : Bool := false
  meteredDoseInhaler : Bool := false
  ownUseOrQualifiedSalesChain : Bool := false
  actualUseForRecovery : Bool := false
  priorPaidCents : Nat := 0
  timelyInhalerClaim : Bool := false
  exportEvidence : Bool := false
  exportRefundEligible : Bool := false
  historicalAdjustedExports : Nat := 0
  historicalAdjustedProduction : Nat := 0
  maximumQuotaTaxCents : Nat := 0
  extraAllowanceTaxCents : Nat := 0
  importsTaxCents : Nat := 0
  otherGroupExportBenefitsCents : Nat := 0
  eligibleNonMakerJanuaryStock : Bool := false
  aggregateRegularPounds : Nat := 0
  aggregateHalonPounds : Nat := 0
  aggregateMethylPounds : Nat := 0
  deriving Repr, ToJson, FromJson
def odcBase (x : OzoneSale) := 535+45*(x.year-1995)
def odcExportCapacity (x : OzoneSale) :=
  x.maximumQuotaTaxCents*x.historicalAdjustedExports/x.historicalAdjustedProduction +
  x.extraAllowanceTaxCents+x.importsTaxCents-x.otherGroupExportBenefitsCents
def odcPackage (x : OzoneSale) :=
  (odcBase x*ozoneTenths x.chemical*x.milliPounds+5000)/10000
def odcStockThreshold (x : OzoneSale) :=
  x.aggregateRegularPounds ≥ 400 || x.aggregateHalonPounds ≥ 50 || x.aggregateMethylPounds ≥ 1000
def odcStock (x : OzoneSale) :=
  x.event == .januaryInventory && x.eligibleNonMakerJanuaryStock && odcStockThreshold x
def zeroOzone (x : OzoneSale) := x.recoveredRecycledInUS ||
  ((x.entirelyConsumedInProduction || x.meteredDoseInhaler) && x.ownUseOrQualifiedSalesChain)
def odcCurrent (x : OzoneSale) : Nat :=
  if !x.usProductionOrEntry then 0 else
  match x.event with
  | .disposition => if zeroOzone x then 0 else
      odcPackage x - (if x.exportEvidence then odcExportCapacity x else 0)
  | .importedProduct => if x.noRegulatedProductTax then 0
      else x.approvedValueMethodDollars?.getD (odcPackage x)
  | .januaryInventory => if odcStock x then odcPackage x-x.priorPaidCents else 0
  | .outside => 0
structure OzoneAccount where
  dutyCents : Nat
  refundCents : Nat
  section34Cents : Nat
  floorStockDueBy : Option California.Date
  deriving Repr, DecidableEq, ToJson
def ozoneNet (x : OzoneSale) : OzoneAccount :=
  let inhaler := x.meteredDoseInhaler && x.actualUseForRecovery
  let amount := if inhaler || (x.entirelyConsumedInProduction && x.actualUseForRecovery)
    then x.priorPaidCents else
    if x.exportRefundEligible then min x.priorPaidCents (odcExportCapacity x) else 0
  let income := if inhaler && !x.timelyInhalerClaim then amount else 0
  ⟨odcCurrent x, amount-income,income,if odcStock x && odcCurrent x>0 then some ⟨x.year,6,30⟩ else none⟩
def ozoneComputed (x : OzoneSale) : Option OzoneAccount :=
  if x.year > 1995 && x.historicalAdjustedExports ≤ x.historicalAdjustedProduction &&
    !(x.exportEvidence && x.exportRefundEligible) then some (ozoneNet x) else none

def ozoneSaleRows (x : OzoneSale) : TradeRows :=
  let charge (b : Bool) := ratioIf b (odcCurrent x) 100
  let imported := x.event == .importedProduct

  [[charge true],
   [charge (x.event == .disposition)],
   [charge imported],
   [ratioIf true (odcBase x*ozoneTenths x.chemical : Nat) 1000],
   [ratioIf true (odcBase x) 100],
   [ratioIf true (ozoneTenths x.chemical) 10],
   [ratioIf true (odcBase x) 100],
   [charge imported],
   [charge (imported && x.approvedValueMethodDollars?.isSome)]]

def ozoneRecoveryRows (x : OzoneSale) : TradeRows :=
  let a := ozoneNet x
  let duty (b : Bool) := ratioIf b a.dutyCents 100
  let consumed := x.entirelyConsumedInProduction
  let medical := x.meteredDoseInhaler
  let external := x.exportEvidence || x.exportRefundEligible
  let year := historicalExportYear x.chemical
  let ceiling (v : Nat) := ratioIf external v 100
  let stock := odcStock x

  List.flatten
    [List.replicate 5 [traceIf x.usProductionOrEntry "Listed ODC with statutory nexus"],
     [[ratioIf true (ozoneTenths x.chemical) 10],
      [duty (x.event == .importedProduct)],
      [duty (x.event == .importedProduct)],
      [duty (x.event == .importedProduct && x.noRegulatedProductTax)],
      [valueIf x.recoveredRecycledInUS 0]],
     List.replicate 6 [valueIf (consumed && x.ownUseOrQualifiedSalesChain) 0],
     List.replicate 4 [ratioIf (consumed && x.actualUseForRecovery) a.refundCents 100],
     [[duty external, ratioIf x.exportRefundEligible a.refundCents 100],
      [ceiling (odcExportCapacity x)],
      [ceiling (x.maximumQuotaTaxCents*x.historicalAdjustedExports/x.historicalAdjustedProduction)],
      [ceiling x.extraAllowanceTaxCents],
      [ceiling x.importsTaxCents],
      [ratioIf external x.historicalAdjustedExports x.historicalAdjustedProduction],
      [countIf external year]],
     List.replicate 4 [countIf (external && year == 1989) year],
     List.replicate 3 [traceIf x.usProductionOrEntry "Statutory US manufacture or entry"],
     [[ratioIf true x.milliPounds 1000],
      [traceIf true "7652(a)(3) and (b)(3) inapplicable"]],
     List.replicate 7 [valueIf (medical && x.ownUseOrQualifiedSalesChain) 0],
     [[ratioIf medical a.refundCents 100, ratioIf medical a.section34Cents 100],
      [duty stock],
      [duty stock],
      [ratioIf stock (odcPackage x) 100],
      [ratioIf stock x.priorPaidCents 100],
      [dateIf stock ⟨x.year,1,1⟩],
      [dateIf stock ⟨x.year,6,30⟩],
      [traceIf stock "Apply 4681 administration and penalties"]]]

def odcExport : OzoneSale :=
  {year := 2025,chemical := .cfc11,event := .disposition,usProductionOrEntry := true,
   milliPounds := 10000, exportEvidence := true,maximumQuotaTaxCents := 100000,
   historicalAdjustedProduction := 200,historicalAdjustedExports := 20,otherGroupExportBenefitsCents := 2000}
def odcInventory : OzoneSale :=
  {odcExport with
   event := .januaryInventory,exportEvidence := false,aggregateRegularPounds := 400,
   eligibleNonMakerJanuaryStock := true,priorPaidCents := 18400}
theorem export_and_inventory_differ :
    odcCurrent odcExport = 10850 ∧ odcCurrent odcInventory = 450 ∧
    odcCurrent {odcInventory with aggregateRegularPounds := 399} = 0 := by decide +kernel

def ozoneExcisesCalcRule (k : String) (x : OzoneSale) : Option (Resolution OzoneAccount) := do
  guard (["US:4681","US:4682"].contains k)
  let r ← ozoneComputed x
  return .onlyWhen true r r

theorem ozoneExcisesCalc_exact (k : String) (x : OzoneSale) (r : OzoneAccount) :
    resolve (ozoneExcisesCalcRule k) x = some r ↔ permits (ozoneExcisesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive OzoneQuestion where
  | ozoneSale (facts : OzoneSale)
  | ozoneRecovery (facts : OzoneSale)
  deriving Repr, ToJson, FromJson

def ozoneExcisesPlan : OzoneQuestion → Plan TradeEffect
  | .ozoneSale x => ⟨"US:4681",ozoneSaleRows x⟩
  | .ozoneRecovery x => ⟨"US:4682",ozoneRecoveryRows x⟩

abbrev ozoneExcisesRule := readPlan ozoneExcisesPlan
theorem ozoneExcises_cases (k : String) (x : OzoneQuestion) (v : Judgments TradeEffect) :
    resolve (ozoneExcisesRule k) x = some v ↔ permits (ozoneExcisesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
