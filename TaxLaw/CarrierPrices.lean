import TaxLaw.DistrictRestitution
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
def propertyCarrierName : Article "CA:7231" :=
  ⟨onFacts (fun _ : Unit => "Motor Carriers of Property Permit Fee Act")⟩
structure PowerUnit where
  excludedHouseholdOrPassengerOperator : Bool
  listedSelfPropelled34500 : Bool
  truckAtLeastTwoAxles : Bool
  paidPropertyTransport : Bool
  ratingLB : Nat
  pickup471 : Bool
  twoAxleDailyRentalNoncommercial : Bool
  truckOrTwoAxleTruckTrailerSolelyListedTowNoncommercial : Bool
def commercial (v : PowerUnit) :=
  !v.excludedHouseholdOrPassengerOperator && !v.pickup471 &&
  !(v.ratingLB < 26001 && (v.twoAxleDailyRentalNoncommercial ||
    v.truckOrTwoAxleTruckTrailerSolelyListedTowNoncommercial)) &&
  (v.listedSelfPropelled34500 || (v.truckAtLeastTwoAxles && v.ratingLB > 10000) || v.paidPropertyTransport)
def carrierClass : Article "CA:7232" :=
  ⟨onFacts (fun xs : List PowerUnit =>
    let cohort := xs.filter commercial
    (cohort.length,cohort.any PowerUnit.paidPropertyTransport))⟩
def protectedHire : Article "CA:7233" :=
  ⟨direct (fun forHireTransportFromEffectiveDate : Bool => forHireTransportFromEffectiveDate)
    (fun _ => "No local excise or license tax on the business as such")⟩
def inLieu : Article "CA:7234" :=
  ⟨asRule ⟨(fun forHireDivision2 : Bool × Bool => forHireDivision2.1),Prod.snd,
    fun _ => "Replaced by uniform license",fun _ => "Not barred by this section"⟩⟩
def safety : Article "CA:7235" :=
  ⟨direct (fun yearAndCarrier34601 : Nat × Bool => yearAndCarrier34601.1 ≥ 2016 && yearAndCarrier34601.2)
    (fun _ => ("Safety","Carrier Inspection"))⟩
def highway : Article "CA:7237" :=
  ⟨onFacts (fun _ : Unit => "Special fund for CHP cargo theft deterrence and carrier and cargo security")⟩
def cargoFund : Article "CA:7238" :=
  ⟨direct (fun designatedPurposeBalance : Bool × Nat => designatedPurposeBalance.1)
    (fun x => (x.2,"Available for legislative appropriation"))⟩
structure Charges where
  safety : Nat
  license : Nat
  inspection : Nat
  deriving DecidableEq, Repr, ToJson
def feeTable (n : Nat) : Charges :=
  if n ≤ 1 then ⟨60,60,130⟩ else
  if n ≤ 4 then ⟨75,125,152⟩ else
  if n ≤ 10 then ⟨200,275,252⟩ else
  if n ≤ 20 then ⟨240,470,573⟩ else
  if n ≤ 35 then ⟨325,650,743⟩ else
  if n ≤ 50 then ⟨430,880,961⟩ else
  if n ≤ 100 then ⟨535,1075,1112⟩ else
  if n ≤ 200 then ⟨635,1300,1463⟩ else
  if n ≤ 500 then ⟨730,1510,1512⟩ else
  if n ≤ 1000 then ⟨830,1715,1600⟩ else
  if n ≤ 2000 then ⟨930,1900,1800⟩ else ⟨1030,2000,2114⟩
structure Fleet where
  intrastateOrdinaryConfirmedDMVRates1996LimitsAndRequiredFee : Bool
  sizeExcluding34500e : Nat
  privateNotForHire : Bool
  seasonalOriginalMonths : Option Nat
  due : Date
  paid : Date
  deriving Repr, ToJson, FromJson
def fees (f : Fleet) : Charges :=
  let x := feeTable f.sizeExcluding34500e
  if f.privateNotForHire then ⟨if f.sizeExcluding34500e ≤ 10 then 35 else x.safety, 0, x.inspection⟩
  else {x with license := (f.seasonalOriginalMonths.map fun n => n*upper x.license 12).getD x.license}
def delinquent (due paid : Date) : Nat :=
  let d := civilDay paid
  if d ≤ civilDay due + 30 then 0 else if d < civilDay (months due 12) then 60
  else if d ≤ civilDay (months due 24) then 80 else 160
structure PermitTotal where
  dollars : Charges
  feePenaltyCents : Nat
  payableCents : Nat
  deriving Repr, DecidableEq, ToJson
def licenseAmount (f : Fleet) : PermitTotal :=
  let z := fees f
  let total := z.safety+z.inspection+z.license
  let late := total*delinquent f.due f.paid
  ⟨z,late,100*total+late⟩
def within (f : Fleet) := f.intrastateOrdinaryConfirmedDMVRates1996LimitsAndRequiredFee &&
  f.sizeExcluding34500e > 0 && f.due.valid2025 && f.paid.valid &&
   !f.seasonalOriginalMonths.any (fun n => f.privateNotForHire || n < 6 || n > 11)
def annualPermit : Article "CA:7236" := ⟨direct within licenseAmount⟩
theorem inspection_owed (f : Fleet) :
    (fees f).inspection = (feeTable f.sizeExcluding34500e).inspection := by
  unfold fees; split <;> rfl
def invoice (f : Fleet) : Except String PermitTotal := do
  if !within f then throw "Confirm intrastate annual or initial seasonal carrier, fleet count, DMV fee table, due date and assessed fee subject to delinquency."
  return licenseAmount f
def freight (units : Nat) (personal : Bool) (season : Option Nat) : Fleet :=
  ⟨true,units,personal,season,⟨2025,5,31⟩,⟨2025,5,30⟩⟩
end TaxLaw.Levy
