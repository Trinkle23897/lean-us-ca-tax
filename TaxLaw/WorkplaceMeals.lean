import TaxLaw.Entertainment
import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean

inductive OfficerFor274 where
  | publicReporting | ifPublicReporting | neither
  deriving Repr, DecidableEq, ToJson, FromJson

structure MealCompensation where
  status : OfficerFor274
  relatedIssuer267or707 : Bool
  properlyIncluded : Nat
  repaidByRecipient : Nat
  fullRequiredValuationIncluded : Bool
  paidAsWagesOrInformationReturnIncludingSmallAmounts : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

inductive UseOfExpense where
  | ordinary | employeeFoodOnPremises
  | employeePay (q : MealCompensation)
  | clientReimbursement (employee termsMet : Bool)
  | recreationPrimarilyForRankAndFile
  | internalMeeting | businessLeagueMeeting | publicAccess | soldAtFullPrice
  | nonemployeePay (q : MealCompensation)
  deriving Repr, DecidableEq, ToJson, FromJson

def paymentForExpense : UseOfExpense → Option MealCompensation
  | .employeePay q | .nonemployeePay q => some q
  | _ => none

def expressException : UseOfExpense → Nat
  | .ordinary => 0 | .employeeFoodOnPremises => 1 | .employeePay _ => 2
  | .clientReimbursement .. => 3 | .recreationPrimarilyForRankAndFile => 4
  | .internalMeeting => 5 | .businessLeagueMeeting => 6
  | .publicAccess => 7 | .soldAtFullPrice => 8 | .nonemployeePay _ => 9

def fullHospitalityException (how : UseOfExpense) (cost : Nat) : Nat :=
  match how with
  | .employeePay q | .nonemployeePay q =>
    let included := if q.paidAsWagesOrInformationReturnIncludingSmallAmounts then q.properlyIncluded else 0
    if q.status == .neither && q.fullRequiredValuationIncluded &&
        q.paidAsWagesOrInformationReturnIncludingSmallAmounts then cost
    else min cost (included+q.repaidByRecipient)
  | .clientReimbursement _ yes => if yes then cost else 0
  | .recreationPrimarilyForRankAndFile | .publicAccess | .soldAtFullPrice => cost
  | _ => 0

def meetingException (how : UseOfExpense) :=
  how == .internalMeeting || how == .businessLeagueMeeting

inductive FoodLocation where
  | ordinary | federallyRequiredCrew (luxury : Bool)
  | domesticWaterway (requiredAtSea luxury : Bool)
  | offshoreOilOrGas | northernPlatformOrCamp (usNorthOf54 : Bool)
  | fishingVessel | fishProcessing (usNorthOf50 outsideMetro : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

def exemptCrewMeals (year : Nat) : FoodLocation → Bool
  | .ordinary => false
  | .federallyRequiredCrew luxury => !luxury
  | .domesticWaterway required luxury => required && !luxury
  | .offshoreOilOrGas => true
  | .northernPlatformOrCamp remote => remote
  | .fishingVessel => year ≥ 2026
  | .fishProcessing north rural => year ≥ 2026 && north && rural

inductive EmployerMealSource where
  | customerOrOrdinaryWorkplace | deMinimis132e1 | facility132e2 | convenience119
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Additional fields describe the portion of an otherwise
    deductible expense that escapes the ordinary limits. Operating
    overhead of an employer eating facility is entered separately. -/
structure HospitalityExpense where
  line : Overhead.Meal
  how : UseOfExpense := .ordinary
  foodFrom : EmployerMealSource := .customerOrOrdinaryWorkplace
  location : FoodLocation := .ordinary
  employerMovingExpenseIncludible82 : Bool := false
  waiverOfPresenceAndLavishnessByRegulation : Bool := false
  facilityOperatingCost : Nat := 0
  /-- Needed when a limited compensation exception spans both
      entertainment and a separately sold or stated meal. -/
  exceptionAllocatedToFood : Option Nat := none
  deriving Repr, ToJson, FromJson

def ordinaryHospitality : HospitalityExpense :=
  {line := ⟨true,true,0,0,true,false,false,false⟩}

def workplaceDisallowance (ca : Bool) (year : Nat) (q : HospitalityExpense) :=
  !ca && year ≥ 2026 && (q.foodFrom == .facility132e2 || q.foodFrom == .convenience119) &&
    q.how != .soldAtFullPrice && !exemptCrewMeals year q.location

def fullMealRate (ca : Bool) (year : Nat) (q : HospitalityExpense) :=
  q.employerMovingExpenseIncludible82 || exemptCrewMeals (if ca then 2025 else year) q.location ||
    (ca && (q.foodFrom == .facility132e2 || q.foodFrom == .deMinimis132e1))

def hospitalityException (q : HospitalityExpense) :=
  let total := Overhead.dollars q.line
  if q.line.separateFullExceptionE2E3E4E7E8E9 then total else fullHospitalityException q.how total

/-- 2025 and the enacted federal 2026 workplace transition. The
    state comparison uses 2025 conformity. A single invoice is
    entertainment unless the separate usual price rule applies. -/
def mealDeduction (ca : Bool) (year : Nat) (q : HospitalityExpense) : Option Nat := do
  guard (year == 2025 || (!ca && year == 2026))
  let base := q.line
  guard (q.facilityOperatingCost == 0 || q.foodFrom == .facility132e2)
  if !base.ordinaryNecessaryAndEstablishedBusinessContact then return 0
  let total := Overhead.dollars base
  guard (!base.separateFullExceptionE2E3E4E7E8E9 || q.how == .ordinary ||
    fullHospitalityException q.how total == total)
  let sheltered := hospitalityException q
  let apportioned ←
    if sheltered == total then some base.foodAmount else if sheltered == 0 || base.foodAmount == 0 then some 0
    else if base.ticketAmount == 0 then some sheltered else q.exceptionAllocatedToFood
  guard (apportioned ≤ base.foodAmount && apportioned ≤ sheltered && sheltered-apportioned ≤ base.ticketAmount)
  let meeting := meetingException q.how
  let blocked := workplaceDisallowance ca year q
  let food := if blocked then 0 else base.foodAmount-apportioned
  let event := base.ticketAmount-(sheltered-apportioned)
  let fully := if blocked then sheltered-apportioned else sheltered
  let overhead := if blocked then 0 else q.facilityOperatingCost
  let permitsFood := base.notLavishAndTaxpayerOrEmployeePresent || q.waiverOfPresenceAndLavishnessByRegulation
  let eligible := !Overhead.singleInvoice base || meeting ||
    (ca && base.caDirectOrAssociatedAndSubstantiated) || q.how == .employeeFoodOnPremises
  let extra := if eligible && permitsFood && fullMealRate ca year q then food else 0
  let eventException := if meeting && !ca then event else 0
  let limited := {base with
    separateFullExceptionE2E3E4E7E8E9 := false,foodAmount := if eligible then food-extra else 0,
    ticketAmount := event-eventException,separateUsualSellingPriceForFood := eligible,
    caDirectOrAssociatedAndSubstantiated := meeting || base.caDirectOrAssociatedAndSubstantiated,
    notLavishAndTaxpayerOrEmployeePresent := permitsFood}
  return fully+extra+overhead+eventException+Overhead.meal ca limited

def employerMeals (source : FoodLocation) : HospitalityExpense :=
  {line := ⟨true,true,900,0,true,false,false,false⟩,foodFrom := .facility132e2,
   how := .employeeFoodOnPremises,location := source,facilityOperatingCost := 200}

def hospitalityTicket (separatePrice : Bool) : HospitalityExpense :=
  {line := ⟨true,true,100,200,separatePrice,true,false,false⟩}

theorem workplace_expenses_by_effective_date :
    mealDeduction false 2025 (employerMeals .ordinary) = some 650 ∧
    mealDeduction true 2025 (employerMeals .ordinary) = some 1100 ∧
    mealDeduction false 2026 (employerMeals .ordinary) = some 0 ∧
    mealDeduction false 2025 (employerMeals (.fishProcessing true true)) = some 650 ∧
    mealDeduction false 2026 (employerMeals (.fishProcessing true true)) = some 1100 ∧
    mealDeduction false 2026 (employerMeals (.fishProcessing true false)) = some 0 :=
  by decide +kernel

theorem ticket_meals_require_separation :
    mealDeduction false 2025 (hospitalityTicket true) = some 50 ∧
    mealDeduction false 2025 (hospitalityTicket false) = some 0 ∧
    mealDeduction true 2025 (hospitalityTicket false) = some 150 ∧
    mealDeduction false 2025 {hospitalityTicket true with how := .recreationPrimarilyForRankAndFile} = some 300 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
