import TaxLaw.MarketEntries
import TaxLaw.VehicleAdValoremAndHousehold
import TaxLaw.LicenseRecovery

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure VehicleCollection where
  submitted : California.Date := ⟨2025,1,1⟩
  firstHighwayUse : California.Date := ⟨2025,1,1⟩
  otherFees : Nat := 0
  registrationAndWeight : Nat := 0
  leasePenalties : Nat := 0
  standingPenalties : Nat := 0
  courtFines : Nat := 0
  interestOrService : Nat := 0
  demandDays : Nat := 0
  initial : Bool := false
  titleTransfer : Bool := false
  paidWithApplication : Bool := false
  timelyNonoperation : Bool := false
  buyerUnaware : Bool := false
  noFaultOrIntent : Bool := false
  deviceForYear : Bool := false
  matchingCard : Bool := false
  feesPaid : Bool := false
  directorWaivedPenalty : Bool := false
  directorWaivedBoth : Bool := false
  leased : Bool := false
  addressesProvided : Bool := false
  lessorPaid : Bool := false
  demandIssued : Bool := false
  bonaFideTransfer : Bool := false
  verifiedOtherCodePenalty : Option Nat := none
  annual : Option AnnualVehicle := none
  loss : Option LicenseFees.Lost := none
  deriving Repr, FromJson, ToJson

structure VehicleAccount where
  due : Option California.Date
  acceptedOnTime : Bool
  license : Option Nat
  penalty10770 : Option Nat
  totalAcceptedCharge : Option Nat
  mayWaivePenalty : Bool
  mayWaiveBoth : Bool
  waivedBoth : Bool
  lesseeOnly : Bool
  joint : Bool
  lienReleased : Bool
  collection : Nat
  lost : Option LicenseFees.Recovery
  deriving Repr, DecidableEq, ToJson

def collectRegistration (x : VehicleCollection) : VehicleAccount :=
  let due := x.annual.map AnnualVehicle.registrationDue
  let assessed := x.annual.map assessVehicle
  let unchanged := assessed.any (·.singleAnnual)
  let fee := if unchanged then some 0 else assessed.bind VehicleLicenseAssessment.license
  let accepted := due.any fun d => d.valid && x.submitted.valid &&
    ((x.submitted.stamp ≤ d.stamp && x.paidWithApplication) ||
     (x.paidWithApplication && LicenseFees.noRenewalPenalty d x.firstHighwayUse x.submitted x.initial
      x.paidWithApplication x.timelyNonoperation x.titleTransfer))
  let relief := LicenseFees.discretionaryWaiver (x.titleTransfer && x.buyerUnaware) x.noFaultOrIntent
       x.feesPaid x.deviceForYear x.matchingCard x.directorWaivedBoth
  let clear := accepted || relief.2.2 || (relief.1 && x.directorWaivedPenalty) ||
       x.annual.any (·.departmentErrorCorrected)
  let penalty := fee.bind fun f => do
    let d ← due
    guard (d.year ≥ 1978 && d.valid && x.submitted.valid)
    let base := f + if x.initial then 0 else x.registrationAndWeight
    return if clear || base == 0 then 0 else LicenseFees.feeRound base 5
  let lease := LicenseFees.leaseCollection x.addressesProvided x.lessorPaid x.demandDays x.bonaFideTransfer
  let total : Option Nat := do
    let base ← fee
    let add ← assessed.bind VehicleLicenseAssessment.transportation
    let verified ← x.verifiedOtherCodePenalty
    return (if relief.2.2 then 0 else base) + (if unchanged then 0 else add) + x.otherFees + verified
  { due := due
    acceptedOnTime := accepted
    license := fee
    penalty10770 := penalty
    totalAcceptedCharge := total
    mayWaivePenalty := relief.1
    mayWaiveBoth := relief.2.1
    waivedBoth := relief.2.2
    lesseeOnly := x.leased && (if x.demandIssued then lease.1 else x.addressesProvided)
    joint := x.leased && x.demandIssued && lease.2.1
    lienReleased := x.leased && x.demandIssued && lease.2.2
    collection := x.leasePenalties + x.standingPenalties + x.courtFines + x.interestOrService
    lost := x.loss.map (LicenseFees.lostBill) }

def applyCollectRegistration (x : VehicleCollection) := some (collectRegistration x)
def vehicleTheft (n : Nat) : VehicleCollection :=
  { loss := some (LicenseFees.dayFromReport n false), annual := some licensedVehicleExample,
    initial := true,paidWithApplication := true,submitted := ⟨2025,1,21⟩ }

theorem registration_days_and_theft :
   (collectRegistration (vehicleTheft 59)).lost.map (·.eligibleAtClaim) = some false ∧
   (collectRegistration (vehicleTheft 60)).lost.map (·.twelfthsOfDollar) = some 864 ∧
   (collectRegistration (vehicleTheft 60)).penalty10770 = some 0 ∧
   (collectRegistration {(vehicleTheft 60) with submitted := ⟨2025,1,22⟩}).penalty10770 = some 78 := by decide +kernel

def vehicleCollect10770Rows (x : VehicleCollection) : TradeRows :=
  let v := collectRegistration x
  let charge (original : Bool) := cashProjection (v.penalty10770.filter fun _ => x.initial == original) (fun z => Int.ofNat z)

  [[charge true],
   [charge false],
   [checkIf (v.due.any (fun d => d.year < 1978)) "Apply rate when penalty was due"]]

def vehicleCollect10851Rows (x : VehicleCollection) : TradeRows :=
  let v := collectRegistration x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.due],
   [dateIf true ⟨1977,7,1⟩]]

def vehicleCollect10856Rows (x : VehicleCollection) : TradeRows :=
  let v := collectRegistration x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (!x.initial && v.acceptedOnTime)],
   [ok (x.titleTransfer && x.timelyNonoperation && v.acceptedOnTime)],
   [ok (x.initial && v.acceptedOnTime)]]

def vehicleCollect10858Rows (x : VehicleCollection) : TradeRows :=
  let v := collectRegistration x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.mayWaivePenalty && x.titleTransfer && x.buyerUnaware)],
   [ok (v.mayWaivePenalty && x.noFaultOrIntent)],
   [ok v.mayWaiveBoth],
   [ok x.deviceForYear],
   [ok x.matchingCard],
   [traceIf v.waivedBoth "Collect waived purchaser charges from defaulting transferor"]]

def vehicleCollect10879Rows (x : VehicleCollection) : TradeRows :=
  let v := collectRegistration x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let release := v.lienReleased
  let sole := v.lesseeOnly

  [[ok x.leased],
   [ok sole],
   [val sole x.leasePenalties],
   [val sole x.standingPenalties],
   [val sole x.courtFines],
   [ok (x.leased && !release)],
   [ok release],
   [val (release && sole) v.collection],
   [ok v.joint],
   [traceIf v.joint "Lessor solely responsible for registration and license"],
   [val v.joint v.collection],
   [traceIf v.joint "No relief under cross-referenced provisions"]]

def vehicleCollect10902Rows (x : VehicleCollection) : TradeRows :=
  let v := collectRegistration x
  let ok (b : Bool) := traceIf b "Applicable"

  [[fractionProjection v.lost (fun r => (Int.ofNat r.twelfthsOfDollar,12))],
   [ok (x.loss.any (fun z => z.declaration != .disqualifyingOrMissing))],
   [cashProjection v.lost (fun z => z.requestFeeDollars)],
   [cashProjection v.lost (·.repayDollars), ok (v.lost.any (·.newOwnerFullVlf))],
   [traceIf x.loss.isSome "Administer refund or credit under DMV regulations"]]

def vehiclePaymentsCalcRule (k : String) (x : VehicleCollection) : Option (Resolution VehicleAccount) := do
  guard (["CA:10770@RTC10770.19986012","CA:10851@RTC10851.197413307","CA:10856@RTC10856.19986001","CA:10858@RTC10858.19837591","CA:10879@RTC10879.199412112","CA:10902@RTC10902.20037192"].contains k)
  let r ← applyCollectRegistration x
  return .onlyWhen true r r

theorem vehiclePaymentsCalc_exact (k : String) (x : VehicleCollection) (r : VehicleAccount) :
    resolve (vehiclePaymentsCalcRule k) x = some r ↔ permits (vehiclePaymentsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive VehiclePaymentsQuestion where
  | vehicleCollect10770 (facts : VehicleCollection)
  | vehicleCollect10851 (facts : VehicleCollection)
  | vehicleCollect10856 (facts : VehicleCollection)
  | vehicleCollect10858 (facts : VehicleCollection)
  | vehicleCollect10879 (facts : VehicleCollection)
  | vehicleCollect10902 (facts : VehicleCollection)
  deriving Repr, ToJson, FromJson

def vehiclePaymentsPlan : VehiclePaymentsQuestion → Plan TradeEffect
  | .vehicleCollect10770 x => ⟨"CA:10770@RTC10770.19986012",vehicleCollect10770Rows x⟩
  | .vehicleCollect10851 x => ⟨"CA:10851@RTC10851.197413307",vehicleCollect10851Rows x⟩
  | .vehicleCollect10856 x => ⟨"CA:10856@RTC10856.19986001",vehicleCollect10856Rows x⟩
  | .vehicleCollect10858 x => ⟨"CA:10858@RTC10858.19837591",vehicleCollect10858Rows x⟩
  | .vehicleCollect10879 x => ⟨"CA:10879@RTC10879.199412112",vehicleCollect10879Rows x⟩
  | .vehicleCollect10902 x => ⟨"CA:10902@RTC10902.20037192",vehicleCollect10902Rows x⟩

abbrev vehiclePaymentsRule := readPlan vehiclePaymentsPlan
theorem vehiclePayments_cases (k : String) (x : VehiclePaymentsQuestion) (v : Judgments TradeEffect) :
    resolve (vehiclePaymentsRule k) x = some v ↔ permits (vehiclePaymentsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
