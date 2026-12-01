import TaxLaw.CheckCorporatePredecessor

namespace TaxLaw.CheckCorporate
open StatutoryCheck Lean
open California (Date)

def beforeSB766 := "CA:6012.3@RTC6012.3.20051286"
def cancellationSB766 := "CA:6012.3@RTC6012.3.20253546"
def restockingSB766 := "CA:6012.3@RTC6012.3.20253547"

/-- Both amounts are net actual amounts. The option can be purchased
    even when the buyer ultimately keeps the car. -/
structure CarCancellation where
  day : Date
  usedMotorVehicle : Bool
  priceRefundedCents : Nat
  optionUnderVehicleCode11713point21 : Bool
  optionPriceCents : Nat
  deriving Repr, ToJson, FromJson

def vehicleExclusion2025 (q : CarCancellation) :=
  if !q.usedMotorVehicle then 0
  else q.priceRefundedCents + (if q.optionUnderVehicleCode11713point21 then q.optionPriceCents else 0)

def ExcludedPrice (q : CarCancellation) (cents : Nat) :=
  (¬q.usedMotorVehicle ∧ cents = 0) ∨
   (q.usedMotorVehicle ∧ ¬q.optionUnderVehicleCode11713point21 ∧ cents = q.priceRefundedCents) ∨
   (q.usedMotorVehicle ∧ q.optionUnderVehicleCode11713point21 ∧
      cents = q.optionPriceCents + q.priceRefundedCents)

def repriceCar (id : String) (q : CarCancellation) :=
  underText beforeSB766 id q.day (vehicleExclusion2025 q)

def RefundLaw (id : String) (q : CarCancellation) :=
  VersionOf (beforeSB766 = ·) id q.day (ExcludedPrice q)

theorem both_vehicle_measures (id : String) (q : CarCancellation) (y : Outcome (Enactment Nat)) :
    repriceCar id q = y ↔ RefundLaw id q y := by
  apply edition (by simp)
  intro c
  unfold vehicleExclusion2025 ExcludedPrice
  cases q.usedMotorVehicle <;> cases q.optionUnderVehicleCode11713point21 <;> simp [eq_comm,Nat.add_comm]

def returnedVehicle : CarCancellation := ⟨⟨2025,7,1⟩,true,275000,true,7500⟩
def earlyCarReturn := rule (RefundLaw cancellationSB766) (repriceCar cancellationSB766)
  (both_vehicle_measures cancellationSB766) returnedVehicle
def laterCarReturn := rule (RefundLaw restockingSB766) (repriceCar restockingSB766)
  (both_vehicle_measures restockingSB766) returnedVehicle

theorem option_without_exercise :
    repriceCar restockingSB766 {returnedVehicle with priceRefundedCents := 0} =
      .special ⟨beforeSB766,false,7500⟩ := by decide +kernel

end TaxLaw.CheckCorporate
