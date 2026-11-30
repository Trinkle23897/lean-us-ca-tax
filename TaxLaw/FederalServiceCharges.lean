import TaxLaw.MarketEntries
import TaxLaw.ExcisesExcludedFromIncome

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure TanningInvoice where
  lampForTanning : Bool
  licensedMedicalPhototherapy : Bool
  qualifiedFitnessFacility : Bool
  allocatedPretaxCents : Nat
  collectedCents : Nat
  deriving Repr, ToJson, FromJson

def salonDue (x : TanningInvoice) : Nat :=
  if x.lampForTanning && !x.licensedMedicalPhototherapy && !x.qualifiedFitnessFacility then
    (x.allocatedPretaxCents+5)/10 else 0
def tanningChargeRows (x : TanningInvoice) : TradeRows :=
  let tax := salonDue x

  [[ratioIf true tax 100],
   [traceIf x.lampForTanning "UV lamp indoor tanning"],
   [traceIf x.lampForTanning "UV lamp indoor tanning"],
   [valueIf x.licensedMedicalPhototherapy 0],
   [traceIf (tax > 0) "Customer tax"],
   [ratioIf (tax > 0) (min x.collectedCents tax) 100],
   [ratioIf (tax > x.collectedCents) (tax-x.collectedCents : Nat) 100]]

structure ProcurementInvoice where
  foreignPerson : Bool
  usContract : Bool
  nonAgreementProducedGoods : Nat
  nonAgreementProvidedServices : Nat
  treatyOrOtherExempt : Nat
  chapter3Cents : Nat
  deriving Repr, ToJson, FromJson

def procurementCents (x : ProcurementInvoice) : Nat :=
  if x.foreignPerson && x.usContract then
    2*(x.nonAgreementProducedGoods+x.nonAgreementProvidedServices-x.treatyOrOtherExempt)
  else 0

def procurementChargeRows (x : ProcurementInvoice) : TradeRows :=
  let charge := procurementCents x

  [[ratioIf true charge 100],
   [traceIf x.usContract "Government of the United States contract"],
   [valueIf x.usContract x.nonAgreementProducedGoods],
   [valueIf x.usContract x.nonAgreementProvidedServices],
   [traceIf x.foreignPerson "Non-US recipient"],
   [ratioIf (charge > 0) (x.chapter3Cents+charge : Nat) 100],
   [traceIf (charge > 0) "Subtitle F as for subtitle A"]]

/-- The effective sale date, prior periods and allocable pretax price reflect
    HHS determinations, any retiming and the applicable Medicare sales rule. -/
structure DrugInvoice where
  sale : CompanyGroupLaw.PriceSale
  initialYear : Nat
  drugListedOn : California.Date
  timingAdjusted : Bool := false
  exportExceptionOrCredit : Bool := false
  deriving Repr, ToJson, FromJson

def agreementStart (x : DrugInvoice) : California.Date :=
  let month := if x.initialYear == 2026 then 10 else 3
  let day := if x.initialYear == 2026 then 2 else 1
  let year := x.drugListedOn.year
  let d : California.Date := ⟨year,month,day⟩
  if x.drugListedOn.stamp < d.stamp then d else ⟨year+1,month,day⟩
def priceStart (x : DrugInvoice) : California.Date :=
  let first := (agreementStart x).year
  if x.initialYear == 2026 then ⟨first+1,8,2⟩ else ⟨first,11,2⟩
def drugTaxBasis (x : DrugInvoice) : Option CompanyGroupLaw.PriceCharge :=
  if x.exportExceptionOrCredit then none else CompanyGroupLaw.designatedSale x.sale

def drugNegotiationRows (x : DrugInvoice) : TradeRows :=
  let t := x.sale.today
  let d := CompanyGroupLaw.dayIndex x.sale
  let p := CompanyGroupLaw.effectiveRate x.sale
  let due := (drugTaxBasis x).isSome
  let rate (r : Nat) := ratioIf (due && p == r) r 100
  let term (b : Bool) (s : String) := checkIf b s

  List.flatten
    [[[ratioIf due (x.sale.netPrice*p : Nat) (100-p)],
      [ratioIf due (x.sale.netPrice*p : Nat) (100-p)],
      [ratioIf due (x.sale.netPrice*100 : Nat) (100-p)],
      [countIf (CompanyGroupLaw.counted t) d],
      [dateIf t.noAgreementPeriod (agreementStart x)],
      [term t.noAgreementPeriod "End at earlier agreement or 1192(c)(1) determination"],
      [term t.noAgreementPeriod "End at earlier agreement or 1192(c)(1) determination"],
      [dateIf t.noPricePeriod (priceStart x)],
      [term t.noPricePeriod "End at earlier fair price agreement or determination"],
      [term t.noPricePeriod "End at earlier fair price agreement or determination"],
      [dateIf t.renegotiationPeriod ⟨x.initialYear-2,11,2⟩],
      [term t.renegotiationPeriod "End at earlier renegotiated price or determination"],
      [term t.renegotiationPeriod "End at earlier renegotiated price or determination"],
      [term t.certifiedInformationPeriod "Overdue certification through submission"],
      [valueIf t.terminationSuspension 0]],
     List.replicate 3 [term t.terminationSuspension "HHS received all terminations and no product covered"],
     List.replicate 3 [term t.terminationSuspension "Last February day following earlier new agreement or coverage"],
     List.replicate 5 [term t.terminationSuspension "Coverage gap, manufacturer discount and Medicaid rebate agreements"],
     [[ratioIf due p 100],
      [rate 65],
      [rate 75],
      [rate 85],
      [rate 95],
      [traceIf x.sale.negotiationEligibleListed "Negotiation eligible and listed"],
      [traceIf x.sale.negotiationEligibleListed "Negotiation eligible and listed"],
      [traceIf x.sale.madeOrEnteredInStatutoryUS "4612(a)(4) US"],
      [countIf true x.initialYear],
      [term due "4132(c) rules, manufacturer use and importer"],
      [traceIf x.timingAdjusted "Secretary retimed sale"],
      [valueIf x.exportExceptionOrCredit 0],
      [term due "Medicare applicable sales allocation and guidance"]]]

inductive FederalInvoice where
  | salon (x : TanningInvoice)
  | procurement (x : ProcurementInvoice)
  | drug (x : DrugInvoice)
  deriving Repr, ToJson, FromJson
inductive InvoiceCharge where
  | salon (remitCents collectorOwnCents : Nat)
  | procurement (paymentTaxCents combinedWithholdingCents : Nat)
  | drug (net : Option CompanyGroupLaw.PriceCharge)
  deriving Repr, DecidableEq, ToJson

def assessInvoice : FederalInvoice → Option InvoiceCharge
  | .salon x => some (.salon (salonDue x) (salonDue x-x.collectedCents))
  | .procurement x =>
    if x.treatyOrOtherExempt ≤ x.nonAgreementProducedGoods+x.nonAgreementProvidedServices then
      some (.procurement (procurementCents x) (x.chapter3Cents+procurementCents x)) else none
  | .drug x =>
    if x.initialYear ≥ 2026 && x.drugListedOn.valid then some (.drug (drugTaxBasis x)) else none

def uvBill : TanningInvoice := ⟨true,false,false,9000,600⟩
def goodsBill : ProcurementInvoice := ⟨true,true,10000,5000,4000,0⟩
def negotiationBill : DrugInvoice := ⟨CompanyGroupLaw.overlapSale false,2026,⟨2023,8,29⟩,false,false⟩
theorem customer_collection_shortfall :
    assessInvoice (.salon uvBill) = some (.salon 900 300) ∧
    assessInvoice (.procurement goodsBill) = some (.procurement 22000 22000) := by decide +kernel
theorem first_price_cycle :
    agreementStart negotiationBill = ⟨2023,10,2⟩ ∧ priceStart negotiationBill = ⟨2024,8,2⟩ ∧
    drugTaxBasis negotiationBill = some ⟨2,65,227500,35⟩ := by decide +kernel

def transactionSurtaxCalcRule (k : String) (x : FederalInvoice) : Option (Resolution InvoiceCharge) := do
  guard (k == match x with
    | .salon _ => "US:5000B"
    | .procurement _ => "US:5000C"
    | .drug _ => "US:5000D")
  let r ← assessInvoice x
  return .onlyWhen true r r

theorem transactionSurtaxCalc_exact (k : String) (x : FederalInvoice) (r : InvoiceCharge) :
    resolve (transactionSurtaxCalcRule k) x = some r ↔ permits (transactionSurtaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive FederalServiceQuestion where
  | tanningCharge (facts : TanningInvoice)
  | procurementCharge (facts : ProcurementInvoice)
  | drugNegotiation (facts : DrugInvoice)
  deriving Repr, ToJson, FromJson

def transactionSurtaxPlan : FederalServiceQuestion → Plan TradeEffect
  | .tanningCharge x => ⟨"US:5000B",tanningChargeRows x⟩
  | .procurementCharge x => ⟨"US:5000C",procurementChargeRows x⟩
  | .drugNegotiation x => ⟨"US:5000D",drugNegotiationRows x⟩

abbrev transactionSurtaxRule := readPlan transactionSurtaxPlan
theorem transactionSurtax_cases (k : String) (x : FederalServiceQuestion) (v : Judgments TradeEffect) :
    resolve (transactionSurtaxRule k) x = some v ↔ permits (transactionSurtaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
