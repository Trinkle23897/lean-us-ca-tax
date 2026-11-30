import TaxLaw.CompanyBusinessTests
import TaxLaw.BusinessExpenses

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
inductive CommuteItem where
  | subsidy | pass | parkingCash | poolParking | bikeWalkOrSharedFacility
  | companyHomeCommute | businessService
  deriving Repr, ToJson, FromJson, DecidableEq

structure SharedCommuting where
  category : CommuteItem
  separateBusinessCost : Nat
  part11TaxpayerReceivingEmployeeServices : Bool := true
  postsecondaryTaxpayer : Bool := false
  paidWeeklyMinutes : Nat := 2400
  fullTimeOffsiteRegularlyCommutingStudent : Bool := false
  schoolK12 : Bool := false
  bulkRidesPerMonth : Nat := 0
  publicBusRailOrFerry : Bool := false
  highwayVehicle : Bool := false
  adultSeats : Nat := 0
  dailyCommuters : Nat := 0
  expectedEmployeeCommuteBP : Nat := 0
  boughtAfterOrAtEnactment : Bool := false
  electedFirstServiceReturn : Bool := false
  dailyContractFixedSubscriptionTaxi : Bool := false
  rideIncidentalToOtherPurpose : Bool := false
  freeParkingDeclinedForEquivalent : Bool := false
  capitalServiceCost : Nat := 0
  incentiveAgainstSoloHomeCommute : Bool := false
  employeeWouldSupplyUnreimbursed : Nat := 0
  facilityMonthsBefore : Nat := 0
  facilityMonthsThisYear : Nat := 0
  deriving Repr, ToJson, FromJson

def employerRides (p : SharedCommuting) := p.part11TaxpayerReceivingEmployeeServices || p.postsecondaryTaxpayer
def rideEmployee (p : SharedCommuting) := p.paidWeeklyMinutes > 480 || p.fullTimeOffsiteRegularlyCommutingStudent
def qualifiedShuttle (p : SharedCommuting) :=
  p.highwayVehicle && p.boughtAfterOrAtEnactment && p.expectedEmployeeCommuteBP≥5000
def companyShuttle (p : SharedCommuting) := qualifiedShuttle p && p.dailyCommuters≥7
def privateBus (p : SharedCommuting) := qualifiedShuttle p && p.adultSeats≥7 && p.electedFirstServiceReturn
def carPool (p : SharedCommuting) := p.dailyCommuters≥2 && p.adultSeats>0 && p.adultSeats<7
def vanPool (p : SharedCommuting) := p.dailyCommuters≥7 && p.adultSeats≥7 && p.adultSeats≤15
def busPool (p : SharedCommuting) := p.dailyCommuters≥16 && p.adultSeats>15
def sharedRide (p : SharedCommuting) := carPool p || vanPool p || busPool p || p.rideIncidentalToOtherPurpose
def transitPass (p : SharedCommuting) := p.publicBusRailOrFerry && p.adultSeats≥16 && p.bulkRidesPerMonth≥40

/-- A subsidy qualifying under two modes is taken once. For a dependent's
    pass, weekly service and student status refer to the sponsoring employee. -/
def commuteParagraph (p : SharedCommuting) : Nat :=
  let employee := rideEmployee p
  if !employerRides p then 0 else
  match p.category with
  | .subsidy =>
    if !employee then 0
    else if vanPool p then 1
    else if busPool p || privateBus p then 2
    else if p.dailyContractFixedSubscriptionTaxi then 4
    else if carPool p then 5 else 0
  | .pass => if employee && transitPass p && !p.schoolK12 then 3 else 0
  | .parkingCash => if employee && p.freeParkingDeclinedForEquivalent then 6 else 0
  | .poolParking => if sharedRide p then 7 else 0
  | .bikeWalkOrSharedFacility => 8
  | .companyHomeCommute => if companyShuttle p then 9 else 0
  | .businessService => if employee && p.incentiveAgainstSoloHomeCommute then 10 else 0

def commuteDeduction (p : SharedCommuting) : Nat :=
  let cost := p.separateBusinessCost
  let through := fun n => Expense.serviceExpense (.facilityImprovement n) cost
  let service := cost - p.capitalServiceCost
  match commuteParagraph p with
  | 0 => 0
  | 8 => through (p.facilityMonthsBefore+p.facilityMonthsThisYear) - through p.facilityMonthsBefore
  | 9 => service
  | 10 => min service p.employeeWouldSupplyUnreimbursed
  | _ => cost

def commuteRows (p : SharedCommuting) : List Finding :=
  let k := commuteParagraph p
  let amount := commuteDeduction p
  let pay := fun n => amountIf (k == n) amount
  let ok := instructionIf
  [amountIf true amount,
   pay 1,
   pay 2,
   pay 3 ++ instructionIf (p.category == .pass && p.schoolK12) "Passes for elementary and secondary school students are excluded.",
   pay 4,
   pay 5,
   pay 6,
   pay 7,
   pay 8 ++ countIf (k == 8) 36,
   pay 9,
   pay 10,
   ok true "Definitions apply to all ten costs.",
   ok (employerRides p) "Eligible employer.",
   ok p.part11TaxpayerReceivingEmployeeServices "Taxable employer.",
   ok p.postsecondaryTaxpayer "Public or private postsecondary institution.",
   ok (rideEmployee p) "Employee includes a qualifying student.",
   ok (p.paidWeeklyMinutes>480) "More than eight hours weekly for pay.",
   ok p.fullTimeOffsiteRegularlyCommutingStudent "Commuting student counts.",
   ok p.fullTimeOffsiteRegularlyCommutingStudent "Registered full-time, lives off designated site and commutes regularly.",
   ok p.incentiveAgainstSoloHomeCommute "Employer alone or jointly sponsors alternatives to a solo commute.",
   ok (companyShuttle p) "Company commuter bus or van.",
   ok (p.dailyCommuters≥7) "At least seven daily.",
   ok (p.expectedEmployeeCommuteBP≥5000) "At least half the miles.",
   ok p.boughtAfterOrAtEnactment "Acquired on or after enactment.",
   ok (vanPool p) "Seven or more daily in a 7–15 seat van.",
   ok (transitPass p) "Bulk purchase of 40 or more rides a month.",
   ok (p.publicBusRailOrFerry && p.adultSeats≥16) "Public transit with 16 or more seats.",
   ok p.dailyContractFixedSubscriptionTaxi "Employer or group contracts for regular prepaid or daily-fare service to preassembled subscribers.",
   ok (sharedRide p) "Pool or transportation incidental to another purpose of the driver.",
   ok (carPool p) "At least two daily with fewer than seven seats including driver.",
   ok (busPool p) "At least sixteen daily and more than fifteen seats.",
   ok (privateBus p) "Qualifying private bus.",
   ok (p.adultSeats≥7) "Seven or more seats including driver.",
   ok (p.expectedEmployeeCommuteBP≥5000) "At least half the expected miles.",
   ok p.boughtAfterOrAtEnactment "Acquired on or after enactment.",
   ok p.electedFirstServiceReturn "Elected on the return for the year placed in service."]

def shareBusSeat : SharedCommuting :=
  {category := .pass, separateBusinessCost := 800, publicBusRailOrFerry := true,
   adultSeats := 16, bulkRidesPerMonth := 40}
def bikeRackThirdYear : SharedCommuting :=
  {category := .bikeWalkOrSharedFacility, separateBusinessCost := 3600,
   facilityMonthsBefore := 30, facilityMonthsThisYear := 12}

theorem commuting_cutoffs :
    commuteDeduction shareBusSeat = 800 ∧
    commuteDeduction {shareBusSeat with paidWeeklyMinutes := 480} = 0 ∧
    commuteDeduction {shareBusSeat with schoolK12 := true} = 0 ∧
    commuteDeduction {shareBusSeat with bulkRidesPerMonth := 39} = 0 ∧
    commuteDeduction bikeRackThirdYear = 600 ∧
    commuteDeduction {bikeRackThirdYear with facilityMonthsBefore := 42} = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
