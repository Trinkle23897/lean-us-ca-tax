import TaxLaw.CheckCorporateRetailCharges
import TaxLaw.CheckCorporateSeparateDuties

namespace TaxLaw.CheckCorporate
open StatutoryCheck Lean
open California (Date)

inductive FuelCharge where
  | liability (t : RetailAct)
  | quarterlyAllocation (net175Cents net400Cents : Int)
  deriving Repr, ToJson, FromJson

inductive DieselDuty where
  | increment (tax : ComponentTax)
  | boardEstimateWithFinanceConcurrenceToPublicTransportationAccount
      (transit99312point1EighthCents agencyForIntercityAndCommuterRail99312point3EighthCents : Int)
  deriving Repr, DecidableEq, ToJson

def fuelDuty (sale : Bool) : FuelCharge → Outcome DieselDuty
  | .liability x => identified DieselDuty.increment (chargeLayer sale .additionalDiesel x)
  | .quarterlyAllocation a b =>
      .ordinary (.boardEstimateWithFinanceConcurrenceToPublicTransportationAccount (8*a + 7*b) b)

def DieselLaw (s : Bool) (q : FuelCharge) (y : Outcome DieselDuty) : Prop :=
  match q with
  | .liability x => Assigned DieselDuty.increment (LayerLaw s .additionalDiesel x) y
  | .quarterlyAllocation a b =>
      ∃ transit rail, transit + rail = 8 * (a + b) ∧ 8 * rail = 8 * b ∧
        y = .ordinary (.boardEstimateWithFinanceConcurrenceToPublicTransportationAccount transit rail)

theorem diesel_and_quarterly_estimate (s : Bool) (q : FuelCharge) (y : Outcome DieselDuty) :
    fuelDuty s q = y ↔ DieselLaw s q y := by
  cases q with
  | liability x => exact assigned (privilege_or_consumption s .additionalDiesel x) _ y
  | quarterlyAllocation a b =>
    simp only [fuelDuty,DieselLaw]
    constructor
    · rintro rfl
      exact ⟨_,_,by omega,rfl,rfl⟩
    · rintro ⟨t,r,net,allot,rfl⟩
      have : r = b := by omega
      have : t = 8*a+7*b := by omega
      simp_all

def distributionDiesel : FuelUse := ⟨.deliverFinishedProcessedFood,true,(SalesAct.pump false false false).use⟩
def fuelForSale := {bookCharge with fuel60022 := some distributionDiesel}
def purchasedFuel := {bookUsed with fuel60022 := some distributionDiesel}
def dieselSales := rule (DieselLaw true) (fuelDuty true) (diesel_and_quarterly_estimate true)
  (.liability fuelForSale)
def dieselConsumed := rule (DieselLaw false) (fuelDuty false) (diesel_and_quarterly_estimate false)
  (.liability purchasedFuel)

structure Agriculture where
  sale : Bool
  act : RetailAct
  deriving Repr, ToJson, FromJson

inductive AgriculturalAllowance where
  | partOneExceptLocalHalf (exemptionPPM : Nat)
      (retainsConstitutionXIII35BradleyBurnsAndDistrictTaxes : Bool)
  deriving Repr, ToJson, DecidableEq

def reliefOnFuel (x : Agriculture) : Outcome AgriculturalAllowance :=
  requireFacts (clearDates x.sale x.act.entry) invoiceGap <|
    assess (subject x.sale .additionalDiesel x.act && x.act.fuel60022.any farmPurchase)
      true (.partOneExceptLocalHalf (Layer.base.ppm + Layer.reserve.ppm + Layer.additionalDiesel.ppm) true)

def AgriculturalLaw (x : Agriculture) (y : Outcome AgriculturalAllowance) :=
  Supported (clearDates x.sale x.act.entry) invoiceGap
    (Determination (Incidence x.sale .additionalDiesel x.act ∧
      ∃ u, x.act.fuel60022 = some u ∧ QualifiedUse u)
      True (fun v => v = .partOneExceptLocalHalf 107500 true) y) y

theorem farm_component_scope (x : Agriculture) (y : Outcome AgriculturalAllowance) :
    reliefOnFuel x = y ↔ AgriculturalLaw x y := by
  apply supported Iff.rfl
  apply determines _ (by simp) (by intro v;simp [Layer.ppm,eq_comm])
  cases x.act.fuel60022 <;> simp [taxable_transaction,farm_delivery_not_processed_food]

def productDelivery : RetailAct :=
  {fuelForSale with fuel60022 := some {distributionDiesel with purpose := .deliverFarmProduct}}

def farmDiesel := rule AgriculturalLaw reliefOnFuel farm_component_scope ⟨true,productDelivery⟩

theorem local_fund_survives_farming :
    chargeLayer true .realignment productDelivery = .ordinary ⟨true,3200,5000,16000000⟩ ∧
    chargeLayer true .additionalDiesel productDelivery = .special ⟨true,3200,57500,0⟩ ∧
    reliefOnFuel ⟨true,fuelForSale⟩ = .outside := by decide +kernel

/-- Dividing the original claimed purchase and the subsequent taxable
    use into separate questions allows a 2025 recapture of an older sale. -/
inductive CertificateIssue where
  | atSaleOrConsumption (sale : Bool) (x : RetailAct)
  | changedUse (bought used : Date) (priceCents : Nat) (terms : SalesAct.DieselUse)
  deriving Repr, ToJson, FromJson

inductive DutyOnFuel where
  | supplementalRatesExempt
  | purchaserAsRetailerOwesSalesTaxWithApplicableInterest
      (deemedSaleDate : Date) (deemedReceiptsCents taxMillionthsOfCent : Nat)
  deriving Repr, ToJson, DecidableEq

def changedFuelDates (b u : Date) :=
  b.valid && salesYear u && 20110701 ≤ b.stamp && b.stamp ≤ u.stamp

def recaptureGap := "Purchase without diesel surcharge since July 2011 and the date of the 2025 changed use"

def dieselDocument : CertificateIssue → Outcome DutyOnFuel
  | .atSaleOrConsumption s t =>
    requireFacts (clearDates s t.entry) invoiceGap <|
      assess (subject s .additionalDiesel t &&
        t.fuel60022.any (fun u => SalesAct.exemptDiesel u.exciseAndCertificate)) true .supplementalRatesExempt
  | .changedUse b d cents f => requireFacts (changedFuelDates b d) recaptureGap <|
    assess (SalesAct.collectLater f) true
      (.purchaserAsRetailerOwesSalesTaxWithApplicableInterest d cents (Layer.additionalDiesel.ppm * cents))

def DieselDocumentation (issue : CertificateIssue) (y : Outcome DutyOnFuel) : Prop :=
  match issue with
  | .atSaleOrConsumption s t =>
    Supported (clearDates s t.entry) invoiceGap
      (Determination (Incidence s .additionalDiesel t ∧
         ∃ u, t.fuel60022 = some u ∧ FuelCertificate u.exciseAndCertificate) True
           (fun v => v = .supplementalRatesExempt) y) y
  | .changedUse b d cents f =>
    Supported (changedFuelDates b d) recaptureGap
      (Determination (f.laterTaxable60050 ∧ f.boughtWithoutSurTaxOnWrittenCertification) True
        (fun v => v = .purchaserAsRetailerOwesSalesTaxWithApplicableInterest d cents
          (17500*cents + 40000*cents)) y) y

theorem exempt_and_later_change (q : CertificateIssue) (y : Outcome DutyOnFuel) :
    dieselDocument q = y ↔ DieselDocumentation q y := by
  cases q with
  | atSaleOrConsumption s t =>
    apply supported Iff.rfl
    apply determines _ (by simp) (by intro v; exact eq_comm)
    cases t.fuel60022 <;> simp [certificate_conditions,taxable_transaction]
  | changedUse b d n f =>
    apply supported Iff.rfl
    apply determines (by simp [SalesAct.collectLater,and_comm]) (by simp)
    intro v
    simp only [Layer.ppm,Nat.add_mul]
    exact eq_comm

def renewedUse : CertificateIssue :=
  .changedUse ⟨2016,9,1⟩ ⟨2025,10,1⟩ 20000 (SalesAct.pump false true true).use

def exciseWaiver := rule DieselDocumentation dieselDocument exempt_and_later_change renewedUse

theorem recapture_uses_rate_at_change :
    dieselDocument renewedUse =
      .special (.purchaserAsRetailerOwesSalesTaxWithApplicableInterest ⟨2025,10,1⟩ 20000 1150000000) := by
  decide +kernel

end TaxLaw.CheckCorporate
