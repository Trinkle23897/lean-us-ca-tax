import TaxLaw.SharedInterestCeiling
import TaxLaw.BusinessExpenses
namespace TaxLaw.CompanyGroupLaw
open Lean
/-- Weekly duration in minutes, registered full-time commuting
    students included even when travel is less frequent than daily. -/
structure WorkerTravel where
    taxableEntityUsingEmployeeServices : Bool
    taxpayerEducationalInstitutionAboveSecondary : Bool
    remuneratedWeeklyMinutes : Nat
    registeredFullTimePostsecondary : Bool
    residentApartFromEmploymentSite : Bool
    regularCommuter : Bool
    deriving Repr,ToJson,FromJson

def supportedWorker (x : WorkerTravel) :=
    (x.taxableEntityUsingEmployeeServices || x.taxpayerEducationalInstitutionAboveSecondary) &&
     (x.remuneratedWeeklyMinutes>480 || (x.registeredFullTimePostsecondary &&
      x.residentApartFromEmploymentSite && x.regularCommuter))

structure CommuteVehicle where
   highwayVehicle : Bool
   employeesAndOthersDaily : Nat
   seating : Nat
   expectedWorkMiles : Nat
   expectedTotalMiles : Nat
   acquiredNoEarlierThanEnactment : Bool
   electedInFirstServiceYear : Bool
   deriving Repr,ToJson,FromJson

def twiceMiles (x : CommuteVehicle) :=
   x.highwayVehicle && x.acquiredNoEarlierThanEnactment && x.expectedTotalMiles>0 &&
    x.expectedWorkMiles≤x.expectedTotalMiles && 2*x.expectedWorkMiles≥x.expectedTotalMiles

inductive CommutePaid where
   | van | car | bus | privateBus
   | transit (bulkPublicBusRailFerry : Bool) (capacity ridesMonthly : Nat) (issuedForK12 : Bool)
   | taxi (contractByEmployerOrGroup dailyPreassembled prepaidOrFare fixedTailoredRouteAndTime : Bool)
   | parkingCash (freeParkingOffered employeeDoesNotNeedIt : Bool)
   | parkingForSharing (freeOrPreferential incidentalRideOrListedPool : Bool)
   | improveFacility (encourageSharingCyclingWalking : Bool)
   | provideBusOrVan (fromHomeNotRequiredBusiness capitalCost : Bool)
   | otherTransport (required employeeOtherwiseBearsCost programSupportsAlternativeToSoloDriving capital : Bool)
   deriving Repr,ToJson,FromJson

/-- Amounts already allocated to the specified mode, beneficiaries
    and purpose. For mixed routes and required transportation,
    separate capital and unreimbursed employee components. -/
def allowedTrip (v : CommuteVehicle) : CommutePaid → Bool
    | .van => v.employeesAndOthersDaily≥7 && v.seating≥7 && v.seating≤15
    | .car => v.employeesAndOthersDaily≥2 && v.seating<7
    | .bus => v.employeesAndOthersDaily≥16 && v.seating>15
    | .privateBus => twiceMiles v && v.seating≥7 && v.electedInFirstServiceYear
    | .taxi contract daily fare route => contract && daily && fare && route
    | .transit bulk size rides school => bulk && size≥16 && rides≥40 && !school
    | .parkingCash offered waived => offered && waived
    | .parkingForSharing lower ride => lower && ride
    | .improveFacility encourages => encourages
    | .provideBusOrVan home capital => twiceMiles v && v.employeesAndOthersDaily≥7 && home && !capital
    | .otherTransport needed unreimbursed incentive capital => needed && unreimbursed && incentive && !capital

structure SubsidyYear where
   worker : WorkerTravel
   vehicle : CommuteVehicle
   mode : CommutePaid
   eligiblePurposeOfBusinessAndPaymentYear : Bool
   cost : Nat
   facilityMonthsBefore : Nat
   facilityMonthsThrough : Nat
   deriving Repr,ToJson,FromJson

def isFacility : CommutePaid → Bool
    | .improveFacility _ => true
    | _ => false

def tripCost (t : SubsidyYear) : Option Nat :=
   if t.facilityMonthsBefore>t.facilityMonthsThrough then none else
   if !supportedWorker t.worker || !t.eligiblePurposeOfBusinessAndPaymentYear ||
        !allowedTrip t.vehicle t.mode then some 0
   else if isFacility t.mode then
      some (Expense.serviceExpense (.facilityImprovement t.facilityMonthsThrough) t.cost-
            Expense.serviceExpense (.facilityImprovement t.facilityMonthsBefore) t.cost)
   else some t.cost

theorem cost_by_year_and_arrangement (t : SubsidyYear) (v : Nat) :
    tripCost t=some v ↔ t.facilityMonthsBefore≤t.facilityMonthsThrough ∧
      v=(if t.eligiblePurposeOfBusinessAndPaymentYear ∧ allowedTrip t.vehicle t.mode ∧
           (t.worker.taxableEntityUsingEmployeeServices ∨ t.worker.taxpayerEducationalInstitutionAboveSecondary) ∧
           ((t.worker.registeredFullTimePostsecondary ∧ t.worker.regularCommuter ∧
             t.worker.residentApartFromEmploymentSite) ∨ 480<t.worker.remuneratedWeeklyMinutes) then
         if isFacility t.mode then
           Research.recognized t.cost 36 t.facilityMonthsThrough-Research.recognized t.cost 36 t.facilityMonthsBefore
         else t.cost else 0) := by
     simp [tripCost,supportedWorker,Expense.serviceExpense];grind

theorem bus_and_van_differ (v : CommuteVehicle) :
   (allowedTrip v .privateBus ↔ twiceMiles v ∧ v.seating≥7 ∧ v.electedInFirstServiceYear) ∧
   (allowedTrip v (.provideBusOrVan true false) ↔ twiceMiles v ∧ v.employeesAndOthersDaily≥7) ∧
   (∀ capitalHome, ¬allowedTrip v (.provideBusOrVan capitalHome true)) := by
      simp [allowedTrip,and_assoc]

def travelExample (n : Nat) (k : CommutePaid) : SubsidyYear :=
    ⟨⟨true,false,n,false,false,false⟩,⟨true,7,8,17000,34000,true,false⟩,k,true,7200,19,31⟩
end TaxLaw.CompanyGroupLaw
