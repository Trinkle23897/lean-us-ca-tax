import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckFederalEmployeeExpenses
open Lean StatutoryCheck

structure Service where
  activePay : Nat
  commissionedOtherThanWarrant : Bool
  designatedServiceAnyPartOfMonth : Bool
  sinaiDutyWithQualifyingSpecialPay : Bool
  qualifyingHospitalizationWithinTimeLimit : Bool
  officerSpecialPay : Nat
  deriving Repr, ToJson, FromJson

def service (x : Service) : Outcome (Nat × Nat) :=
  let eligible := x.designatedServiceAnyPartOfMonth || x.sinaiDutyWithQualifyingSpecialPay ||
    x.qualifyingHospitalizationWithinTimeLimit
  let cap := if x.commissionedOtherThanWarrant then 10758+x.officerSpecialPay else x.activePay
  let excluded := if eligible then min x.activePay cap else 0
  .ordinary (excluded,x.activePay-excluded)

def serviceLaw (x : Service) (y : Outcome (Nat × Nat)) :=
  let taxable :=
    if ¬x.designatedServiceAnyPartOfMonth ∧ ¬x.qualifyingHospitalizationWithinTimeLimit ∧
       ¬x.sinaiDutyWithQualifyingSpecialPay then x.activePay
    else if x.commissionedOtherThanWarrant then x.activePay - 10758 - x.officerSpecialPay else 0
  y = .ordinary (x.activePay-taxable, taxable)

theorem service_agrees (x : Service) (y : Outcome (Nat × Nat)) :
    service x = y ↔ serviceLaw x y := by
  simp [service,serviceLaw]; grind

def serviceRule := rule serviceLaw service service_agrees ⟨12000,true,false,true,false,225⟩

structure Moving where
  activeDutyMilitary : Bool
  underOrders : Bool
  permanentStationChange : Bool
  reasonablePersonalPropertyAndStorage : Nat
  reasonableTravelAndLodgingExMeals : Nat
  eligibleEmployerRepayment : Nat
  deriving Repr, ToJson, FromJson

def moving (x : Moving) : Outcome (Nat × Nat × Nat) :=
  let cost := x.reasonablePersonalPropertyAndStorage + x.reasonableTravelAndLodgingExMeals
  let paid := x.eligibleEmployerRepayment
  if x.activeDutyMilitary && x.underOrders && x.permanentStationChange then
    .ordinary (min paid cost, cost-paid, paid-cost)
  else .ordinary (0,0,paid)

def movingLaw (x : Moving) (y : Outcome (Nat × Nat × Nat)) :=
  let cost := x.reasonableTravelAndLodgingExMeals + x.reasonablePersonalPropertyAndStorage
  let paid := x.eligibleEmployerRepayment
  if ¬x.activeDutyMilitary ∨ ¬x.permanentStationChange ∨ ¬x.underOrders then y = .ordinary (0,0,paid)
  else if cost < paid then y = .ordinary (cost,0,paid-cost)
  else y = .ordinary (paid,cost-paid,0)

theorem moving_agrees (x : Moving) (y : Outcome (Nat × Nat × Nat)) :
    moving x = y ↔ movingLaw x y := by
  simp [moving,movingLaw]; grind

def movingRule := rule movingLaw moving moving_agrees ⟨true,true,true,3500,1500,6000⟩

structure Commuting where
  monthlyQualifiedTransitAndVan : Nat
  monthlyQualifiedParking : Nat
  qualifiedBicycleReimbursement : Nat
  otherCommutingCost : Nat
  otherRequiredForSafety : Bool
  ordinaryMealCost : Nat
  eligibleDOTAwayMealCost : Nat
  deriving Repr, ToJson, FromJson

def commuting (x : Commuting) : Outcome (Nat × Nat × Nat × Nat) :=
  let pass := x.monthlyQualifiedTransitAndVan
  let park := x.monthlyQualifiedParking
  let bike := x.qualifiedBicycleReimbursement
  let excluded := min pass 325 + min park 325
  let employer := bike + (if x.otherRequiredForSafety then x.otherCommutingCost else 0)
  .ordinary (excluded,pass+park+bike-excluded,employer,50*x.ordinaryMealCost+80*x.eligibleDOTAwayMealCost)

def commutingLaw (x : Commuting) (y : Outcome (Nat × Nat × Nat × Nat)) :=
  let bike := x.qualifiedBicycleReimbursement
  let excess := (x.monthlyQualifiedTransitAndVan-325) + (x.monthlyQualifiedParking-325)
  let deductible := if x.otherRequiredForSafety then x.otherCommutingCost+bike else bike
  y = .ordinary (x.monthlyQualifiedParking+x.monthlyQualifiedTransitAndVan-excess,excess+bike,deductible,
    x.ordinaryMealCost*50+x.eligibleDOTAwayMealCost*80)

theorem commuting_agrees (x : Commuting) (y : Outcome (Nat × Nat × Nat × Nat)) :
    commuting x = y ↔ commutingLaw x y := by
  simp [commuting,commutingLaw]; grind

def commutingRule := rule commutingLaw commuting commuting_agrees ⟨400,250,20,0,false,100,40⟩

theorem two_exclusions :
    moving ⟨false,true,true,2000,1000,2000⟩ = .ordinary (0,0,2000) ∧
    moving ⟨true,true,true,2000,1000,2000⟩ = .ordinary (2000,1000,0) ∧
    service ⟨12000,true,false,true,false,225⟩ = .ordinary (10983,1017) ∧
    service ⟨12000,false,false,true,false,225⟩ = .ordinary (12000,0) := by decide +kernel

end TaxLaw.CheckFederalEmployeeExpenses
