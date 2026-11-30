import TaxLaw.ExpenseReference

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def foodAndJourneyRows (x : BusinessVoucher) (v : Option Nat) : CreditRows :=
  let meal := voucherMeal x.cost
  let h := meal.getD ordinaryHospitality
  let p := h.line
  let trip := (voucherTrip x.cost).getD defaultTrip
  let t := trip.fare
  let s := h.location
  let eligible := meal.isSome && v.isSome
  let paid := mealDeduction false x.year h
  let exempt := hospitalityException h
  let special : Bool := exempt > 0
  let crew := exemptCrewMeals x.year s
  let inland := match s with | .domesticWaterway .. => true | _ => false
  let north := match s with | .fishProcessing n _ => n | _ => false
  let rural := match s with | .fishProcessing _ r => r | _ => false
  let fishing := match s with | .fishProcessing .. | .fishingVessel => true | _ => false
  let companion := t.accompanied && !trip.qualifyingMove217
  let water := trip.luxuryWaterDailyMaxima
  let onShip := trip.meeting.any (·.onShip)
  let bike := match x.cost with | .commute _ _ b => b | _ => false
  let commute := match x.cost with | .commute .. => true | _ => false
  let transition := x.year ≥ 2026
  let denied := workplaceDisallowance false x.year h
  let food := eligible && p.foodAmount > 0
  let rateException := special || fullMealRate false x.year h
  [[money (eligible && paid.isSome) (paid.getD 0),note eligible "Hospitality amount before any additional travel cap"],
   [note (food && p.notLavishAndTaxpayerOrEmployeePresent) "Reasonable expense"],
   [note (food && p.notLavishAndTaxpayerOrEmployeePresent) "Taxpayer or employee present"],
   [note (food && (special || h.waiverOfPresenceAndLavishnessByRegulation)) "Exception to section (k)"],
   [money (food && special) exempt],[note h.waiverOfPresenceAndLavishnessByRegulation "Regulatory exception"],
   [money (commute && v.isSome) (v.getD 0),
    note (bike && !transition) "Prior §274(l)(2) excepts qualified bicycle reimbursements through 2025"],
   [money (water.isSome && !onShip && !trip.servicesExceptionE2E3E4E7E8E9) (2*(water.getD []).sum)],
   [note (onShip || trip.servicesExceptionE2E3E4E7E8E9) "Exception to water transportation limit"],
   [note onShip "Apply convention limit instead"],
   [note trip.servicesExceptionE2E3E4E7E8E9 "Specified expense outside water transportation cap"],
   [note trip.educationAsTravel "Travel as education disallowed"],
   [money (companion && v.isSome) (v.getD 0),note trip.qualifyingMove217 "Separate §217 move"],
   [note (companion && t.companionIsEmployee) "Companion is an employee"],
   [note (companion && t.companionHasBusinessPurpose) "Bona fide business purpose"],
   [note (companion && t.companionCouldDeduct) "Expense would be deductible by traveler"],
   [rateWhen (food && !denied && !p.dotHoursDutyAndAwayFromHome) 5000,
    note food "Limit only the otherwise deductible amount outside exceptions"],
   [note rateException "Exception to food percentage cap"],
   [money special exempt],
   [note h.employerMovingExpenseIncludible82 "Employer deduction for taxable moving expense"],
   [note crew "Certain crew, platform or processing meals"],
   [note (s == .federallyRequiredCrew false) "Required meals for commercial crew"],
   [note (inland && crew) "Qualifying domestic waterway vessel"],
   [note inland "Great Lakes, Saint Lawrence Seaway or inland waterways"],
   [note (inland && crew) "Required by federal law if operated at sea"],
   [note (s == .offshoreOilOrGas) "Offshore oil or gas operation"],
   [note (s == .northernPlatformOrCamp true) "Covered US operation north of 54 degrees"],
   [note (fishing && !transition) "New fishing exception first applies after 2025"],
   [note (transition && s == .fishingVessel) "Fishing, fish processing or tender vessel"],
   [note (transition && north && rural) "Qualifying commercial fish processing facility"],
   [note (transition && north) "US north of 50 degrees latitude"],
   [note (transition && rural) "Outside a metropolitan statistical area"],
   [note true "Temporary restaurant-meal exception expired"],
   [note food "Restaurant food treated under ordinary limits"],
   [note food "Payment after December 31, 2022"],
   [note (s == .federallyRequiredCrew true || s == .domesticWaterway true true) "Exclude luxury vessel from crew exceptions",
    note h.employerMovingExpenseIncludible82 "Moving expense exception applies to employer"],
   [rateWhen (food && !denied && p.dotHoursDutyAndAwayFromHome) 8000],
   [note denied "Post-2025 workplace meal disallowance",
    note (transition && (crew || h.how == .soldAtFullPrice)) "Statutory exception to workplace restriction"],
   [money (h.foodFrom == .facility132e2) h.facilityOperatingCost,
    note (denied && h.foodFrom == .facility132e2) "Disallow facility operation and associated meals"],
   [note (denied && h.foodFrom == .convenience119) "Disallow §119(a) meals"],
   [note true "Apply allocation, substantiation, gift and meal regulations"]]

inductive ExpenseLimitation where
  | businessCost (voucher : BusinessVoucher)
  deriving Repr, ToJson, FromJson

def expenseVoucherPlan : ExpenseLimitation → Plan CreditEffect
  | .businessCost x =>
    let allowed := costAfter274 false x
    let event := (voucherTrip x.cost).bind (·.meeting)
    ⟨"US:274",restrictions274 x allowed ++ conventionRows event allowed ++
       achievementRows x.cost allowed ++ foodAndJourneyRows x allowed⟩

abbrev ordinaryVoucherRule := readPlan expenseVoucherPlan
theorem ordinaryVoucher_cases (k : String) (x : ExpenseLimitation) (v : Judgments CreditEffect) :
    resolve (ordinaryVoucherRule k) x = some v ↔ permits (ordinaryVoucherRule k) x v :=
  prescribed_effect _ _ _

def workerCanteen (year : Nat) (loc : FoodLocation) : BusinessVoucher :=
  {verifiedVoucher (.hospitality (employerMeals loc)) with year := year}

def shipMeeting (signed : Bool) : BusinessVoucher :=
  verifiedVoucher (.trip
    {defaultTrip with fare := {defaultTrip.fare with allocableFare := 1800},meeting := some (floatingConvention signed)})

end TaxLaw.BusinessCreditsLaw
