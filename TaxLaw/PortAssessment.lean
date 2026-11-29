import TaxLaw.RegulatoryFunds
namespace TaxLaw.Environmental
open SourceReading Procedure Merchants Lean
structure PortCall where
 day : Date
 arrivalHere : Bool
 tonnage : Nat
 otherwiseSubject71200 : Bool
 exempt71202 : Bool
 fromOutside : Bool
 solelyInterCaliforniaWithoutOutsidePortOrEEZ : Bool
 assessedOn : Date
 authorizedReturnPeriodEnd : Option Date
 usQualifyingCommercialCargo : Bool
 usExempt : Bool
 exported : Bool
 usValueDollars : Nat
 classificationAndRouteConfirmed : Bool
 deriving Repr,ToJson,FromJson
def owed (x : PortCall) :=
 x.arrivalHere && x.tonnage≥300 && x.otherwiseSubject71200 && !x.exempt71202 &&
 x.fromOutside && !x.solelyInterCaliforniaWithoutOutsidePortOrEEZ
def deadline (x : PortCall) :=
 match x.authorizedReturnPeriodEnd with
 | none => Stamped.plus 30 x.assessedOn
 | some d => monthEndAfter d 1
structure PortDues where
 onVesselOwnerOrOperatorDollars : Nat
 onCargo800thsDollar : Nat
 californiaPayBy : Option Date
 deriving Repr,DecidableEq,ToJson
def charges (x : PortCall) : PortDues :=
 ⟨if owed x then 1000 else 0,
  SpecialExcise.portDuty x.usValueDollars x.usQualifyingCommercialCargo x.exported x.usExempt,
  if owed x then some (deadline x) else none⟩
def visit (x : PortCall) : Except String PortDues := do
 let d := x.authorizedReturnPeriodEnd.getD x.assessedOn
 if !x.day.valid2025 || !x.classificationAndRouteConfirmed ||
     (x.arrivalHere && x.fromOutside==x.solelyInterCaliforniaWithoutOutsidePortOrEEZ) ||
     (owed x && (!d.valid || d.stamp<x.day.stamp)) then
   throw "Check 2025 rate, fully classified voyage and independent cargo tax, assessment or reporting period."
 return charges x
theorem same_state_voyage (x : PortCall) (h : x.solelyInterCaliforniaWithoutOutsidePortOrEEZ=true) :
 (charges x).onVesselOwnerOrOperatorDollars=0 := by simp [charges,owed,h]
theorem cargo_export (x : PortCall) (h : x.exported=true) :
 (charges x).onCargo800thsDollar=0 := by simp [charges,SpecialExcise.portDuty,h]
def arrival (outside : Bool) : PortCall :=
 ⟨⟨2025,4,5⟩,true,300,true,false,outside,!outside,⟨2025,5,3⟩,none,true,false,false,80000,true⟩
def title_44000 : Article "CA:44000" :=
  ⟨CivicProperty.institution "Marine Invasive Species Fee Collection Law."⟩
def department_44001 : Article "CA:44001" :=
  ⟨authority_43007.rule⟩
def meaning_44002 : Article "CA:44002" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (applicable71200,expressOverride) := q
    applicable71200 && !expressOverride)⟩
def voyage_44003 : Article "CA:44003" :=
  ⟨onFacts visit⟩
def register_44004 : Article "CA:44004" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (person55002,subject71215) := q
    person55002 && subject71215)⟩
def due_44005 : Article "CA:44005" :=
  ⟨onFacts deadline⟩
def instead_44006 : Article "CA:44006" :=
  ⟨onFacts (fun q : Bool × Date × Bool =>
    let (authorized,periodEnd,eachVoyageAndRequiredCallListed) := q
    if authorized then some (monthEndAfter periodEnd 1,eachVoyageAndRequiredCallListed) else none)⟩
def fund_44007 : Article "CA:44007" :=
  ⟨CivicProperty.institution "Treasurer deposits fees, interest and penalties in Marine Invasive Species Control Fund."⟩
end TaxLaw.Environmental
