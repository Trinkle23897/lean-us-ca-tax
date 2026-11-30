import TaxLaw.MotorFuelEconomy

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

structure PriorVehicle where
  ratings : MotorRatings
  bought : Date
  placed : Date
  firstSixtyThousand : Option Date := none
  originalUse : Bool
  manufactured : Bool
  roadNonrail : Bool
  wheels : Nat
  acquiredForUseOrLease : Bool
  sellerToExempt50b3or4 : Bool := false
  leasedToExempt : Bool := false
  writtenAmountDisclosed : Bool := false
  foreignProperty50b1 : Bool := false
  emissionsCompliant : Bool
  safetyCompliant : Bool
  alsoEligible30D : Bool
  electedOut : Bool
  excludedCreditFor179 : Nat
  businessBps : Nat
  availablePersonalTax : Nat
  priorUses : Nat
  recaptureIssue : Bool
  certificationsGroupingAndClaimYearVerified : Bool
  deriving Repr, ToJson, FromJson

def vehicleCutoff (x : PriorVehicle) := Marketplace.soldBy (toOldEngine x.ratings)
def exemptSeller (x : PriorVehicle) :=
  x.sellerToExempt50b3or4 && !x.leasedToExempt && x.writtenAmountDisclosed
def manufacturerPercent (x : PriorVehicle) :=
  if phasedModel x.ratings then remainingModelPct x.bought x.firstSixtyThousand else 100
def vehicleTentative (x : PriorVehicle) :=
  DRD.ratio (manufacturerPercent x) 100 (motorSchedule x.ratings x.placed)
def vehicleKnown (x : PriorVehicle) :=
  x.certificationsGroupingAndClaimYearVerified && motorFactsKnown x.ratings &&
    x.bought.valid && x.placed.valid && x.bought.stamp ≤ x.placed.stamp &&
    !x.firstSixtyThousand.any (fun d => !d.valid || d.year < 2006) &&
    x.businessBps ≤ 10000 && x.excludedCreditFor179 ≤ vehicleTentative x
def vehicleQualified (x : PriorVehicle) :=
  x.bought.stamp ≤ vehicleCutoff x && x.placed.year ≥ 2006 &&
    vehicleKnown x && !x.foreignProperty50b1 && !x.alsoEligible30D && !x.electedOut &&
    x.manufactured && x.roadNonrail && x.wheels ≥ 4 && x.emissionsCompliant && x.safetyCompliant &&
    x.originalUse && (if x.sellerToExempt50b3or4 then exemptSeller x else x.acquiredForUseOrLease) &&
    oldPowertrain x.ratings
def motorCredit (x : PriorVehicle) :=
  if vehicleQualified x then vehicleTentative x-x.excludedCreditFor179 else 0
def businessMotor (x : PriorVehicle) :=
  if exemptSeller x then motorCredit x else DRD.ratio x.businessBps 10000 (motorCredit x)
def personalMotor (x : PriorVehicle) := min x.availablePersonalTax (motorCredit x-businessMotor x)
/-- 2025 Form 3800 lists §30B carryforwards. For an older purchase first
    placed in 2025, return the statutory calculation for date review. -/
def motorBalance (x : PriorVehicle) : Option CreditLot :=
  if !vehicleQualified x || x.recaptureIssue || x.placed.year ≥ 2025 || x.priorUses > businessMotor x then none
  else some {component := .c30B,origin := x.placed.year,firstCarryYear := 2006,
             dollars := businessMotor x-x.priorUses}

def cellCar : MotorRatings :=
  {system := .fuelCell, group := .passenger, gvwr := 5500,inertiaClass := 4500,cityTenths := 530,
   modelYear := 2021,bin5AfterEnactment := true,oxygenAndOnboardHydrogen := true}
def cellOwner : PriorVehicle :=
  {ratings := cellCar,bought := ⟨2021,12,31⟩,placed := ⟨2021,12,31⟩,
   originalUse := true, manufactured := true,roadNonrail := true,wheels := 4,
   acquiredForUseOrLease := true,emissionsCompliant := true,safetyCompliant := true,
   alsoEligible30D := false,electedOut := false,excludedCreditFor179 := 0,businessBps := 6750,
   availablePersonalTax := 2300,priorUses := 1250,recaptureIssue := false,
   certificationsGroupingAndClaimYearVerified := true}

theorem new_motor_purchase_barred (x : PriorVehicle) (recent : 20250101 ≤ x.bought.stamp) :
    motorCredit x = 0 := by
  have ended := Marketplace.prior_purchases (toOldEngine x.ratings)
  have fails : ¬ x.bought.stamp ≤ vehicleCutoff x := by unfold vehicleCutoff; omega
  simp [motorCredit,vehicleQualified,fails]

theorem cell_limit_split_and_carry :
    motorCredit cellOwner = 8000 ∧ businessMotor cellOwner = 5400 ∧ personalMotor cellOwner = 2300 ∧
    (motorBalance cellOwner).map CreditLot.dollars = some 4150 ∧
    (motorBalance {cellOwner with placed := ⟨2022,1,1⟩}).map CreditLot.origin = some 2022 ∧
    motorCredit {cellOwner with bought := ⟨2022,1,1⟩,placed := ⟨2022,1,1⟩} = 0 := by decide +kernel

def methaneMix (weight pct : Nat) : MotorRatings :=
  {cellCar with
    system := .alternative, fuel := .lng, gvwr := weight,group := .other,
    alternativeShareBps := pct, efficientCombinationCertified := true,californiaOrder := true,
    strictestStandardAtApplicableDate := true, recommendedPrice := 120000,comparisonPrice := 70000}

theorem mixed_motor_limits :
    motorSchedule (methaneMix 14000 9000) ⟨2010,1,1⟩ = 0 ∧
    motorSchedule (methaneMix 14001 8999) ⟨2010,1,1⟩ = 14000 ∧
    motorSchedule (methaneMix 26001 9000) ⟨2010,1,1⟩ = 28800 ∧
    oldMotorFuel (.methanolBps 8499) = false := by decide +kernel
end TaxLaw.BusinessCreditsLaw
