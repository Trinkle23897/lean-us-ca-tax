import TaxLaw.UseFuels
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
inductive Power where
 | lpg | dme | dmeLpg | cng | lng | lowGasAlcohol | ordinary
 deriving Repr, DecidableEq, FromJson, ToJson
/-- Rates are hundredths of a cent per statutory unit. For CNG the unit
    is 126.67 standard cubic feet or 5.66 lb, for LNG it is 6.06 lb. -/
def unitPrice (ordinaryCents : Nat) : Power → Nat
 | .lpg | .dme | .dmeLpg => 600
 | .cng => 887
 | .lng => 1017
 | .lowGasAlcohol => 50*ordinaryCents
 | .ordinary => 100*ordinaryCents
def canElect (interstate : Bool) (fuel : Power) :=
 !interstate && fuel != Power.ordinary && fuel != Power.lowGasAlcohol
def fullFee (passenger : Bool) (unladen : Nat) :=
 if passenger || unladen ≤ 4000 then 36
 else if unladen ≤ 8000 then 72 else if unladen ≤ 12000 then 120 else 168
def possibilities (interstate passenger : Bool) (fuel : Power) (unladen months : Nat) : Option Nat :=
 if canElect interstate fuel && months>0 && months≤12 then some (fullFee passenger unladen/12*months)
 else none
theorem no_interstate_flat (passenger : Bool) (fuel : Power) (w m : Nat) :
 possibilities true passenger fuel w m = none := by simp [possibilities,canElect]
theorem equal_month_charges (p : Bool) (w : Nat) :
 fullFee p w / 12 * 12 = fullFee p w := by unfold fullFee; grind
def ordinaryAlternative (day : Date) (federalReduced allocationsReduced : Bool) (usCents : Nat) : Option Nat :=
 if !day.valid || day.stamp<19900801 then none
 else
  let ordinary := 14 + min 4 (day.year-1990)
  some (ordinary+(if federalReduced && allocationsReduced then 15-usCents else 0))
def representationSafeHarbor : Power → Bool
 | .dme | .dmeLpg | .cng | .lng => true
 | _ => false
structure PowerUse where
 day : Date
 fuel : Power
 ordinaryCoveredNotIndependentlyExempt : Bool
 interstate : Bool
 passengerCar : Bool
 weight : Nat
 authorizedAddedMonths : Option Nat
 actuallyPaidFlatForPeriod : Bool
 representedPaymentInWriting : Bool
 quantityInWholeStatutoryUnits : Nat
 deriving Repr,FromJson,ToJson
structure Choice where
 flatOptionDollars : Option Nat
 taxPerUnitHundredthCent : Nat
 usageHundredthCentDue : Nat
 specialWrittenSellerRelief : Bool
 deriving Repr,DecidableEq,ToJson
def useCharge (p : PowerUse) : Except String Choice :=
 if !p.day.valid2025 || !p.ordinaryCoveredNotIndependentlyExempt then
  .error "Check date, unit, coverage and exemptions."
 else
 let fee := possibilities p.interstate p.passengerCar p.fuel p.weight (p.authorizedAddedMonths.getD 12)
 if fee.isNone && (p.actuallyPaidFlatForPeriod || p.authorizedAddedMonths.isSome) then
  .error "Flat election is unavailable for these facts."
 else
 let rate := unitPrice 18 p.fuel
 let due := if p.actuallyPaidFlatForPeriod then 0 else rate*p.quantityInWholeStatutoryUnits
 .ok ⟨fee,rate,due,representationSafeHarbor p.fuel && p.representedPaymentInWriting⟩
def cng (prepaid interstate : Bool) : PowerUse :=
 ⟨⟨2025,8,1⟩,.cng,true,interstate,true,3500,none,prepaid,true,500⟩
theorem actual_payment_needed (p : PowerUse) (v : Choice) (ok : useCharge p = .ok v) :
 v.usageHundredthCentDue =
  if p.actuallyPaidFlatForPeriod then 0 else v.taxPerUnitHundredthCent*p.quantityInWholeStatutoryUnits := by
 unfold useCharge at ok
 grind
def rateForUse_8651 : Article "CA:8651" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Nat × Bool =>
    let (day,taxesReduced,allocationsReduced,federalCents,priorExemptionAtReduction) := q
    (ordinaryAlternative day taxesReduced allocationsReduced federalCents,priorExemptionAtReduction && taxesReduced))⟩
def quantityDue_8651_4 : Article "CA:8651.4" :=
  ⟨direct (fun p : PowerUse => p.fuel == .dmeLpg) useCharge⟩
def quantityDue_8651_5 : Article "CA:8651.5" :=
  ⟨direct (fun p : PowerUse => p.fuel == .lpg) useCharge⟩
def quantityDue_8651_6 : Article "CA:8651.6" :=
  ⟨direct (fun p : PowerUse => p.fuel == .cng || p.fuel == .lng) useCharge⟩
def quantityDue_8651_9 : Article "CA:8651.9" :=
  ⟨direct (fun p : PowerUse => p.fuel == .dme) useCharge⟩
def annualOption_8651_7 : Article "CA:8651.7" :=
  ⟨onFacts useCharge⟩
def alcoholRate_8651_8 : Article "CA:8651.8" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (ethanolOrMethanol,total,gasDiesel,baseCents) := q
    if ethanolOrMethanol && total>0 && 100*gasDiesel≤15*total then some (unitPrice baseCents .lowGasAlcohol) else none)⟩
end TaxLaw.FuelSale
