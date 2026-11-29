import TaxLaw.FuelAdvances
import TaxLaw.CollectionLien
import TaxLaw.Secured
namespace TaxLaw.ExciseSecurity
open SourceReading Procedure Merchants Lean
structure Amounts where
 tax : Nat
 interest : Nat
 penalty : Nat
 deriving FromJson,ToJson,Repr
def principalInterest (a : Amounts) := a.tax + a.interest
def full (a : Amounts) := principalInterest a + a.penalty
structure FuelVehicle where
 taxableUseInCalifornia : Option Date
 qualifiedMotorVehicle : Bool
 vehicleOrCoveredPersonalProperty : Bool
 resolvedByPaymentOrSale : Bool
 amounts : Amounts
 deriving FromJson,ToJson,Repr
structure VehicleLien where
 attachedOn : Option Date
 currentSecured : Nat
 againstPrivate : Nat
 deriving DecidableEq,ToJson,Repr
def attached (diesel : Bool) (f : FuelVehicle) :=
 if f.vehicleOrCoveredPersonalProperty && (!diesel || f.qualifiedMotorVehicle) then
   f.taxableUseInCalifornia
 else none
def held (diesel : Bool) (f : FuelVehicle) :=
 (attached diesel f).isSome && !f.resolvedByPaymentOrSale
def vehicle (diesel : Bool) (f : FuelVehicle) : VehicleLien :=
 if held diesel f then ⟨attached diesel f,full f.amounts,principalInterest f.amounts⟩
 else ⟨attached diesel f,0,0⟩
theorem skips_penalty (d : Bool) (f : FuelVehicle) (h : held d f) :
 (vehicle d f).currentSecured - (vehicle d f).againstPrivate = f.amounts.penalty := by
 simp [vehicle,h,full]
theorem cleared (d : Bool) (f : FuelVehicle) (h : f.resolvedByPaymentOrSale) :
 (vehicle d f).currentSecured = 0 := by simp [vehicle,held,h]
theorem diesel_qualification (f : FuelVehicle) (h : f.qualifiedMotorVehicle=false) :
 (vehicle true f).attachedOn = none := by simp [vehicle,held,attached,h]
def confirmDiesel (f : FuelVehicle) : Except String VehicleLien :=
 if f.taxableUseInCalifornia.any (fun d => !d.valid) then .error "Invalid operation date."
 else .ok (vehicle true f)
def demoDiesel (qualified discharged : Bool) : FuelVehicle :=
 ⟨some ⟨2025,9,12⟩,qualified,true,discharged,⟨100000,5000,10000⟩⟩
def priorDebt (includeInterest : Bool) (r : Rank) (a : Amounts) :=
 if preferred r then a.tax + a.penalty + (if includeInterest then a.interest else 0)
 else 0
theorem prior_lien_protected (i : Bool) (r : Rank) (a : Amounts)
 (p : r.priorRecordedOrPerfected) : priorDebt i r a = 0 := by
 simp [priorDebt,preferred,p]
def clearTransfer (passenger paidOrSecured alreadyIssued : Bool) :=
 (paidOrSecured,passenger || alreadyIssued)
def railReal (due filed : Date) (unpaidValidRecord : Bool) (extensions : List Date)
 (released : Bool) :=
 if !unpaidValidRecord || released || !(withinMonths due 48 filed) then none else
 let latest := extensions.foldl (fun start ext =>
    if withinMonths start 120 ext then ext else start) filed
 some (filed,months latest 120)
def preference_30321 : Article "CA:30321" :=
  ⟨onFacts (fun q : Rank × Amounts =>
    let (rank,a) := q
    priorDebt true rank a)⟩
def preference_32386 : Article "CA:32386" :=
  ⟨preference_30321.rule⟩
def preference_38531 : Article "CA:38531" :=
  ⟨preference_30321.rule⟩
def preference_40157 : Article "CA:40157" :=
  ⟨preference_30321.rule⟩
def preference_41124 : Article "CA:41124" :=
  ⟨preference_30321.rule⟩
def preference_43446 : Article "CA:43446" :=
  ⟨preference_30321.rule⟩
def preference_45607 : Article "CA:45607" :=
  ⟨preference_30321.rule⟩
def preference_55207 : Article "CA:55207" :=
  ⟨preference_30321.rule⟩
def preference_46462 : Article "CA:46462" :=
  ⟨preference_30321.rule⟩
def preference_50138 : Article "CA:50138" :=
  ⟨onFacts (fun q : Rank × Amounts =>
    let (rank,a) := q
    priorDebt false rank a)⟩
def release_32364 : Article "CA:32364" :=
  ⟨mayReleaseOrSubordinate.rule⟩
def release_38525 : Article "CA:38525" :=
  ⟨release_32364.rule⟩
def release_43414 : Article "CA:43414" :=
  ⟨release_32364.rule⟩
def release_45452 : Article "CA:45452" :=
  ⟨release_32364.rule⟩
def release_46422 : Article "CA:46422" :=
  ⟨release_32364.rule⟩
def release_50124 : Article "CA:50124" :=
  ⟨release_32364.rule⟩
def release_55142 : Article "CA:55142" :=
  ⟨release_32364.rule⟩
def security_60441 : Article "CA:60441" :=
  ⟨onFacts (vehicle true)⟩
def security_8991 : Article "CA:8991" :=
  ⟨onFacts (vehicle false)⟩
def attachment_60442 : Article "CA:60442" :=
  ⟨onFacts (attached true)⟩
def attachment_8992 : Article "CA:8992" :=
  ⟨onFacts (attached false)⟩
def retention_60443 : Article "CA:60443" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (paidInFull,soldInPayment) := q
    !(paidInFull || soldInPayment))⟩
def retention_8993 : Article "CA:8993" :=
  ⟨retention_60443.rule⟩
def privatePriority_60444 : Article "CA:60444" :=
  ⟨onFacts (fun f : FuelVehicle => (vehicle true f).againstPrivate)⟩
def privatePriority_8994 : Article "CA:8994" :=
  ⟨onFacts (fun f : FuelVehicle => (vehicle false f).againstPrivate)⟩
def dmv_8995 : Article "CA:8995" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (passenger,paid,secured,certificate) := q
    clearTransfer passenger (paid || secured) certificate)⟩
def railCars_11491 : Article "CA:11491" :=
  ⟨onFacts (fun q : Bool × Amounts =>
    let (assessedOwnerPersonal,a) := q
    if assessedOwnerPersonal then full a else 0)⟩
def railWhen_11492 : Article "CA:11492" :=
  ⟨onFacts (fun levyYear : Nat => Secured.Moment.mk ⟨levyYear,1,1⟩ 1)⟩
def railHeld_11493 : Article "CA:11493" :=
  ⟨retention_60443.rule⟩
def railPriority_11494 : Article "CA:11494" :=
  ⟨onFacts (fun q : Bool × Amounts =>
    let (coveredPrivateClaim,a) := q
    if coveredPrivateClaim then full a else 0)⟩
def realty_11495 : Article "CA:11495" :=
  ⟨onFacts (fun q : Date × Date × Bool × List Date × Bool =>
    let (due,filed,completeUnpaidClaim,validExtensions,released) := q
    railReal due filed completeUnpaidClaim validExtensions released)⟩
def railRelease_11496 : Article "CA:11496" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (sufficient,noJeopardy) := q
    sufficient || noJeopardy)⟩
end TaxLaw.ExciseSecurity
