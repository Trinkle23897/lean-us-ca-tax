import TaxLaw.SalesRates
namespace TaxLaw.SalesAct
open SourceReading California Lean

structure DieselUse where
  exemptPart31 : Bool
  backup60058 : Bool
  payment60108 : Bool
  payment60502_2 : Bool
  suppliedCompleteCertificate : Bool
  boughtWithoutSurTaxOnWrittenCertification : Bool
  laterTaxable60050 : Bool
  deriving ToJson, FromJson, Repr

def exemptDiesel (p : DieselUse) :=
  ((p.exemptPart31 && !p.backup60058 && !p.payment60108) || p.payment60502_2) &&
    p.suppliedCompleteCertificate

def collectLater (p : DieselUse) :=
  p.boughtWithoutSurTaxOnWrittenCertification && p.laterTaxable60050

def paidExemption : Article "CA:6357.3" := ⟨direct (fun _ => true) (fun x =>
  (exemptDiesel x,collectLater x,
   "From 2011-07-01. If misused purchaser owes §6051.8 as retailer at taxable use on original price plus interest."))⟩

-- Regulation 1533.2. Restrict sale to one identified use,
-- no mixed storage, omitted certificate, or deferred refund.
def agricultural : Article "CA:6357.1" := ⟨direct
  (fun farmingIncludingDeliveryOrFoodProcessing : Bool => farmingIncludingDeliveryOrFoodProcessing)
  (fun _ => "Remove Part 1 other than §§6051.2/6201.2. Retain Article XIII §35, Bradley-Burns and district taxes.")⟩

def dieselRate (d : Date) := if d.stamp ≥ 20171101 then 57500 else 17500

-- For periods before that change the then-applicable version
-- must be established. The §99312.3 amount is inside the uplift.
def dieselRule := direct (fun t : Date × DieselUse => !exemptDiesel t.2) (fun t =>
  let r := dieselRate t.1
  let rail := if r = 57500 then 5000 else 0
  (r,r-rail,rail,"Quarterly net transfers to Public Transportation Account with Finance concurrence."))

def dieselSale : Article "CA:6051.8" := ⟨dieselRule⟩
def dieselUse : Article "CA:6201.8" := ⟨dieselRule⟩

structure Fuel where
  date : Date
  location : Sales.Location
  fullTaxablePriceCents : Nat
  farmOrProcessingQualifiedWithEvidence : Bool
  use : DieselUse
  deriving ToJson, FromJson, Repr

structure FuelBill where
  districtPPM : Nat
  statewidePPM : Nat
  totalPPM : Nat
  dueOnSaleCents : Nat
  buyerOnChangedUseCents : Nat
  owesInterest : Bool
  deriving ToJson, Repr, DecidableEq

def fuelBill (x : Fuel) (district : Nat) : FuelBill :=
  let state := if x.farmOrProcessingQualifiedWithEvidence then 5000+5000+12500
    else composite true true + (if exemptDiesel x.use then 0 else dieselRate x.date)
  let later := collectLater x.use
  ⟨district,state,state+district,ppm x.fullTaxablePriceCents (state+district),
    if later then ppm x.fullTaxablePriceCents (dieselRate x.date) else 0,later⟩

def fuel (x : Fuel) : Except String FuelBill := do
  let some rate := Sales.locationRate x.date x.location | throw "Verify location and 2025 date"
  if (x.use.boughtWithoutSurTaxOnWrittenCertification && !exemptDiesel x.use) ||
     (x.farmOrProcessingQualifiedWithEvidence && x.use.laterTaxable60050) then
    throw "Review competing exemptions, invalid certificate or change of farm use"
  return fuelBill x (rate-Sales.statewide)

theorem keep_district (x : Fuel) (d : Nat) (farm : x.farmOrProcessingQualifiedWithEvidence = true) :
    (fuelBill x d).totalPPM = 22500+d := by simp [fuelBill,farm]

theorem certificate_essential (x : DieselUse) (no : x.suppliedCompleteCertificate = false) :
    exemptDiesel x = false := by simp [exemptDiesel,no]

def pump (farm exempt changed : Bool) : Fuel :=
  ⟨⟨2025,8,1⟩,.verifiedAllIn Sales.statewide,100000,farm,⟨exempt,false,false,false,exempt,exempt,changed⟩⟩

theorem published_fuel_rates :
    ((fuel (pump false false false)).toOption.map (·.totalPPM)) = some 130000 ∧
    ((fuel (pump true false false)).toOption.map (·.totalPPM)) = some 22500 ∧
    ((fuel (pump false true true)).toOption.map (·.buyerOnChangedUseCents)) = some 5750 :=
  by decide +kernel

end TaxLaw.SalesAct
