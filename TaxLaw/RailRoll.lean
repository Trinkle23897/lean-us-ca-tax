import TaxLaw.FuelPermit
namespace TaxLaw.Railcars
open SourceReading Procedure Merchants Lean
structure Car where
 transportsOnRailInCalifornia : Bool
 railroadOrAmtrakOwner : Bool
 throughOrMileageRailContract : Bool
 partOfRailroadPropertyAssessment : Bool
 privatePassengerOwnerPaysTransportation : Bool
 railroadOrAmtrakLessee : Bool
 deriving Repr,FromJson,ToJson
def included (x : Car) :=
 x.transportsOnRailInCalifornia && !(x.railroadOrAmtrakOwner || x.throughOrMileageRailContract ||
  x.partOfRailroadPropertyAssessment || x.privatePassengerOwnerPaysTransportation || x.railroadOrAmtrakLessee)
def life (alpha : String) (ageAtPurchase : Nat) :=
 (if ["S","Q","F","P","V"].contains alpha then 22 else 25) - ageAtPurchase
def residual (years elapsed : Nat) := max years (5*(years-elapsed))
def valueRatio (alpha : String) (ageAtPurchase wholeYears additionalAgeAtBetterment : Nat) :=
 let remaining := life alpha ageAtPurchase - additionalAgeAtBetterment
 if remaining==0 then none else some (residual remaining wholeYears,5*remaining)
theorem depreciation_cap (years elapsed cost : Nat) :
 cost*years ≤ cost*residual years elapsed ∧ cost*residual years elapsed ≤ cost*(5*years) := by
 have lo : years ≤ residual years elapsed := by unfold residual;omega
 have hi : residual years elapsed ≤ 5*years := by unfold residual;omega
 exact ⟨Nat.mul_le_mul_left cost lo,Nat.mul_le_mul_left cost hi⟩
structure Presence where
 californiaDays : Nat
 daysInRequiredRepairFacilityNotQualified : Nat
 laborMinutes : Nat
 substantiatedAdditionalDays : Nat
 deriving Repr,FromJson,ToJson
def daysExcluded (x : Presence) :=
 if x.laborMinutes≤600 then 0 else min x.californiaDays
  (min x.daysInRequiredRepairFacilityNotQualified (90+x.substantiatedAdditionalDays))
def assessableDays (x : Presence) := x.californiaDays - daysExcluded x
theorem ten_hours_no_reduction (x : Presence) (h : x.laborMinutes ≤ 600) :
 assessableDays x = x.californiaDays := by simp [assessableDays,daysExcluded,h]
theorem no_more_without_proof (x : Presence) (h : x.substantiatedAdditionalDays=0) :
 daysExcluded x ≤ 90 := by unfold daysExcluded;grind
structure RailYear where
 car : Car
 aaClass : String
 capitalizedCostDollars : Nat
 acquisitionAge : Nat
 elapsedYears : Nat
 single2025ClassSingleCarWholeYearsNoBetterments : Bool
 presence2024 : Presence
 confirmedAnnualDayDivisor : Nat
 reportLateNoAbatement : Bool
 deriving Repr,FromJson,ToJson
structure RailBill where
 assessedByBoardHere : Bool
 lifeYears : Nat
 days : Nat
 allocatedFullValueCents : Nat
 afterRailRatioCents : Nat
 penaltyValueCents : Nat
 estimatedCents : Nat
 ignoringRatioCents : Nat
 deriving Repr,DecidableEq,ToJson
def rounded (num den : Nat) := (num+den/2)/den
def assess (x : RailYear) (n d : Nat) : RailBill :=
 let dayCount := assessableDays x.presence2024
 let val := 100*x.capitalizedCostDollars*n*dayCount
 let den := d*x.confirmedAnnualDayDivisor
 let ratio := 584
 let penalty := if x.reportLateNoAbatement then 1 else 0
 let tax := fun r => rounded (val*r*(10+penalty)*1151) (den*1000*10*100000)
 ⟨true,d/5,dayCount,rounded val den,rounded (val*ratio) (den*1000),
  rounded (val*ratio*penalty) (den*10000),tax ratio,tax 1000⟩
def assess25 (x : RailYear) : Except String RailBill := do
 if !x.single2025ClassSingleCarWholeYearsNoBetterments || x.aaClass.length != 1 ||
   !x.aaClass.toList.all (fun c => c>='A' && c≤'Z') ||
   ![365,366].contains x.confirmedAnnualDayDivisor ||
   x.presence2024.californiaDays>366 ||
   assessableDays x.presence2024>x.confirmedAnnualDayDivisor ||
   x.presence2024.daysInRequiredRepairFacilityNotQualified>x.presence2024.californiaDays then
   throw "Confirm class, 2024 physical presence and annual car-day allocation for lien date 2025."
 if !included x.car then return ⟨false,0,0,0,0,0,0,0⟩
 let some (n,d) := valueRatio x.aaClass x.acquisitionAge x.elapsedYears 0 |
   throw "Verify the service life at acquisition and Board instructions."
 return assess x n d
def tank (extraMinute extraProof : Bool) : RailYear :=
 ⟨⟨true,false,false,false,false,false⟩,"T",125000,0,5,true,
 ⟨366,100,if extraMinute then 601 else 600,if extraProof then 10 else 0⟩,366,false⟩
def name_11201 : Article "CA:11201" :=
  ⟨CivicProperty.institution "Private Railroad Car Tax Law"⟩
def car_11203 : Article "CA:11203" :=
  ⟨onFacts (fun q : Car × Bool × Bool =>
    let (x,leased,rebutted) := q
    (included x,if rebutted then none else some leased))⟩
def person_11204 : Article "CA:11204" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (listedPrivatePerson,groupActsAsUnit) := q
    listedPrivatePerson || groupActsAsUnit)⟩
def class_11206 : Article "CA:11206" :=
  ⟨onFacts (fun aarCodeUnderUMLER : String => if aarCodeUnderUMLER.length==1 then some aarCodeUnderUMLER else none)⟩
def liability_11251 : Article "CA:11251" :=
  ⟨onFacts (fun q : Car × Bool =>
    let (x,intoOutOrThrough) := q
    included x && intoOutOrThrough)⟩
def inLieu_11252 : Article "CA:11252" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (levied,carOrAppurtenance,stateOrLocalAdValorem) := q
    levied && carOrAppurtenance && stateOrLocalAdValorem)⟩
def value_11291 : Article "CA:11291" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (total,fixedLocationServiceItems) := q
    total-fixedLocationServiceItems)⟩
def usefulLife_11292 : Article "CA:11292" :=
  ⟨onFacts (fun q : String × Nat × Nat × Nat =>
    let (code,age,elapsed,improvementYearsIntoLife) := q
    valueRatio code age elapsed improvementYearsIntoLife)⟩
def average_11293 : Article "CA:11293" :=
  ⟨onFacts (fun q : List Presence × Nat × Nat =>
    let (sameClass,days,valuePerCar) := q
    if days>0 then some ((sameClass.map assessableDays).sum*valuePerCar,days) else none)⟩
def repair_11294 : Article "CA:11294" :=
  ⟨onFacts daysExcluded⟩
def taxRoll_11401 : Article "CA:11401" :=
  ⟨onFacts assess25⟩
def statewide_11403 : Article "CA:11403" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat =>
    let (allTaxes,uniformRateTaxes,specialLevies,assessed,uniformStateProperty) := q
    if assessed>uniformStateProperty then some (allTaxes-uniformRateTaxes-specialLevies,assessed-uniformStateProperty) else none)⟩
end TaxLaw.Railcars
