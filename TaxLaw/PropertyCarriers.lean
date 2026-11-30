import TaxLaw.ExemptionComponents
import TaxLaw.CarrierPrices

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Levy
open California (Date)
namespace CarrierFormats
deriving instance Repr, ToJson, FromJson for PowerUnit
end CarrierFormats

inductive Hauling where | intrastate | mixed | solelyInterstateOrForeign
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Each listed unit is owned, registered or leased. Vehicles are
unique, the second field marks a §34500(e) fee exclusion. -/
structure TransportPermit where
  trucks : List (PowerUnit × Bool)
  householdOrPassenger : Bool
  statePermitCarrier : Bool
  hauling : Hauling
  initialInterstatePermit : Bool := true
  interstateRegistration : Bool := false
  federalAuthorityRequired : Bool := false
  currentAuthorityCopy : Bool := false
  affidavitOfExemption : Bool := false
  caIntrastateMiles : Option Nat := none
  caMiles : Nat := 0
  totalMiles : Nat := 0
  originalTerm : Option Nat := none
  addedMonths : Nat := 0
  inspectionDollars : Option Nat
  safetyAndLicenseCeiling1996 : Option Nat := none
  feeConditionsConfirmed : Bool
  localDivision2 : Bool := false
  due : Date
  paid : Date
  deriving Repr, ToJson, FromJson

namespace TransportPermit
def vehicles (x : TransportPermit) := x.trucks.filter fun q=> commercial q.1
def count (x : TransportPermit) := (x.vehicles.filter fun v=>!v.2).length
def carrier (x : TransportPermit) := !x.householdOrPassenger && !x.vehicles.isEmpty
def forHire (x : TransportPermit) := x.carrier && x.vehicles.any (fun q=>q.1.paidPropertyTransport)
def mustRegister (x : TransportPermit) := x.forHire && x.hauling != .intrastate
def attachments (x : TransportPermit) :=
  if x.federalAuthorityRequired then x.currentAuthorityCopy else x.affidavitOfExemption
def miles (x : TransportPermit) : Option (Nat × Nat) :=
  match x.hauling with
  | .intrastate => some (1,1)
  | .solelyInterstateOrForeign => some (0,1)
  | .mixed =>
    let ca := x.caIntrastateMiles.getD x.caMiles
    if x.totalMiles>0 && ca≤x.caMiles && x.caMiles≤x.totalMiles then some (ca,x.totalMiles) else none
def fleet (x : TransportPermit) : Fleet :=
  ⟨x.feeConditionsConfirmed,x.count,!x.forHire,x.originalTerm,x.due,x.paid⟩
def term (x : TransportPermit) : Bool :=
  match x.originalTerm with
  | none=>x.addedMonths==0
  | some n=>x.forHire && x.hauling==Hauling.intrastate && n≥6 && n+x.addedMonths≤11
def owes (x : TransportPermit) :=
  x.carrier && x.hauling != .solelyInterstateOrForeign &&
  (x.hauling != .mixed || x.initialInterstatePermit)
def adjustedFee (x : TransportPermit) :=
  let c := fees x.fleet
  if x.addedMonths>0 then 5+x.addedMonths*(((feeTable x.count).license+11)/12)
  else c.safety+c.license

/-- CIF supplied from the applicable adjusted schedule. DMV's initial
interstate permit prorates the other fees but leaves CIF whole. -/
def baseCents (x : TransportPermit) : Option Nat := do
  guard (x.feeConditionsConfirmed && x.due.valid && x.paid.valid && x.due.year≥2016)
  if !x.owes then return 0
  guard (x.statePermitCarrier && x.count>0 && x.term)
  let (n,d) ← x.miles
  let cap ← if x.count≤10 then x.safetyAndLicenseCeiling1996 else some x.adjustedFee
  let scaled := 100*n*min cap x.adjustedFee
  guard (scaled%d==0)
  let inspection ← if x.addedMonths==0 then x.inspectionDollars else some 0
  return scaled/d+100*inspection
def percent (x : TransportPermit) := delinquent x.due x.paid
def penaltyCents (x : TransportPermit) : Option Nat := do
  let b ← x.baseCents
  guard (b*x.percent%100==0)
  return b*x.percent/100
def payable (x : TransportPermit) : Option Nat := do
  return (← x.baseCents)+(← x.penaltyCents)
def payment (value : Option Nat) :=
  installmentLine value.isSome (value.getD 0) ++
    missingEstimate value.isNone "Obtain DMV fee and term, mileage, historical ceiling and any applicable rounding."
def title (x : TransportPermit) : List EstimateLine :=
  [taxLine true "Motor Carriers of Property Permit Fee Act.",metTest x.carrier]
def classes (x : TransportPermit) : List EstimateLine :=
  [payment x.payable,metTest x.carrier,metTest x.forHire,numbers true x.vehicles.length,
   fractionAtRow x.miles.isSome (x.miles.getD (0,1)) ++ numbers true x.count,
   metTest (x.carrier && !x.forHire),metTest (x.hauling== .solelyInterstateOrForeign) ++
     metTest (x.mustRegister && x.interstateRegistration),metTest (x.federalAuthorityRequired && x.currentAuthorityCopy),
   metTest (!x.federalAuthorityRequired && x.affidavitOfExemption),
   taxLine (x.mustRegister && x.attachments) "DMV grants registration on application, payment and compliance.",metTest x.householdOrPassenger]
def substitutes (x : TransportPermit) : List EstimateLine :=
  [taxLine (x.forHire && !x.localDivision2) "Uniform fee in lieu of local business taxes.",metTest x.localDivision2]
def safetyFees (x : TransportPermit) : List EstimateLine :=
  [metTest (x.owes && x.statePermitCarrier && x.due.year≥2016),quarterDate true ⟨2016,1,1⟩]
def feesDue (x : TransportPermit) : List EstimateLine :=
  let a := x.owes
  let cap := x.count≤10
  let c := fees x.fleet
  let p := fun n=>rateAtRow (a && x.percent==n) n 100
  let cycle := 2017+5*((x.due.year-2017)/5)
  [payment x.payable,baseLine (a && x.forHire) c.license,
   baseLine (a && !x.forHire) c.safety ++ taxLine (!x.forHire) "No for-hire operation without license fee.",
   knownDollars x.inspectionDollars,numbers a x.count,baseLine (a && x.originalTerm.isSome) x.adjustedFee,
   payment x.baseCents,baseLine (cap && x.safetyAndLicenseCeiling1996.isSome) (x.safetyAndLicenseCeiling1996.getD 0),
   payment x.penaltyCents,p 60,p 80,p 160,taxLine a "Safety and related penalties in Motor Vehicle Account.",
   taxLine a "Inspection receipts and penalties deposited and available for inspections.",
   taxLine a "Allocate fees proportionately and defray reasonable costs.",
   quarterDate true ⟨cycle,1,30⟩ ++ quarterDate true ⟨cycle,7,1⟩,quarterDate true ⟨2016,1,1⟩]
end TransportPermit

def hauler (miles : Option Nat) : TransportPermit :=
  { trucks:=[(⟨false,false,true,true,10001,false,false,false⟩,false)],householdOrPassenger:=false,
    statePermitCarrier:=true,hauling:= .mixed,caIntrastateMiles:=miles,caMiles:=60,totalMiles:=100,
    inspectionDollars:=some 130,safetyAndLicenseCeiling1996:=some 120,feeConditionsConfirmed:=true,
    due:=⟨2025,5,31⟩,paid:=⟨2025,6,30⟩ }

theorem mileage_fallback_protects_inspections :
    (hauler (some 25)).payable=some 16000 ∧ (hauler none).payable=some 20200 ∧
    ({hauler none with hauling:= .solelyInterstateOrForeign} : TransportPermit).payable=some 0 ∧
    ({hauler none with paid:=⟨2025,7,1⟩} : TransportPermit).payable=some 32320 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
