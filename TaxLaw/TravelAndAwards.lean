import TaxLaw.WorkplaceMeals

namespace TaxLaw.BusinessCreditsLaw
open Lean

deriving instance Repr, ToJson, FromJson for Overhead.Trip, Overhead.Gift

structure BusinessMeeting where
  investmentActivity212 : Bool := false
  otherPayorIncludibleAndReported : Bool := false
  northAmericanArea : Bool := true
  eligibleCaribbeanCountry : Bool := false
  approvedExchangeAgreement : Bool := false
  discriminatoryFindingInEffect : Bool := false
  directlyRelatedToActiveBusiness : Bool := false
  equallyReasonableAfterComparingMeetingSponsorAndMembership : Bool := false
  onShip : Bool := false
  registeredUS : Bool := false
  allPortsUSOrPossession : Bool := false
  signedAndAttachedAttendeeProgramDaysHoursAndInformation : Bool := false
  signedAndAttachedSponsorScheduleHoursAttendedAndInformation : Bool := false
  priorCruiseMeetingsForIndividual : Nat := 0
  deriving Repr, ToJson, FromJson

def northAmericanMeeting (p : BusinessMeeting) :=
  p.northAmericanArea || (p.eligibleCaribbeanCountry && p.approvedExchangeAgreement &&
    !p.discriminatoryFindingInEffect)
def attendanceProof (p : BusinessMeeting) :=
  p.signedAndAttachedAttendeeProgramDaysHoursAndInformation &&
    p.signedAndAttachedSponsorScheduleHoursAttendedAndInformation

def meetingDeduction (p : BusinessMeeting) (cost : Nat) :=
  if p.otherPayorIncludibleAndReported then cost
  else if p.investmentActivity212 then 0
  else if !northAmericanMeeting p && !(p.directlyRelatedToActiveBusiness &&
    p.equallyReasonableAfterComparingMeetingSponsorAndMembership) then 0
  else if !p.onShip then cost
  else if p.directlyRelatedToActiveBusiness && p.registeredUS && p.allPortsUSOrPossession &&
      attendanceProof p then min cost (2000-p.priorCruiseMeetingsForIndividual)
  else 0

structure ExpenseTrip where
  fare : Overhead.Trip
  foreignBetweenNonDomesticEndpoints : Bool := false
  educationAsTravel : Bool := false
  qualifyingMove217 : Bool := false
  luxuryWaterDailyMaxima : Option (List Nat) := none
  separatelyStatedMeals : Option HospitalityExpense := none
  servicesExceptionE2E3E4E7E8E9 : Bool := false
  meeting : Option BusinessMeeting := none
  deriving Repr, ToJson, FromJson

def defaultTrip : ExpenseTrip :=
  {fare := ⟨true,0,0,0,false,false,false,false,false,0⟩}

/-- Use a separate record for each traveler. The fare includes
    other business costs subject to the same allocation. Meals are
    the identified business portion and limited before applying
    any twice-per-diem cap. -/
def travelDeduction (ca : Bool) (year : Nat) (p : ExpenseTrip) : Option Nat := do
  let t := p.fare
  let foreign := p.foreignBetweenNonDomesticEndpoints
  guard (t.nonbusinessDays ≤ t.allocationDays &&
    (!foreign || (t.durationForOneWeekRule > 0 && t.allocationDays > 0)) &&
    p.luxuryWaterDailyMaxima.all (fun days => !days.isEmpty && days.all (· > 0)))
  if !t.ordinaryNecessaryAndBusinessPrimary || p.educationAsTravel ||
      (t.accompanied && !p.qualifyingMove217 &&
        !(t.companionIsEmployee && t.companionHasBusinessPurpose && t.companionCouldDeduct)) then return 0
  let limited := {t with
    accompanied := false,durationForOneWeekRule := if foreign then t.durationForOneWeekRule else 0}
  let food ← p.separatelyStatedMeals.mapM (mealDeduction ca year)
  let total := Overhead.foreignTravel limited + food.getD 0
  let water := if p.meeting.any (·.onShip) || p.servicesExceptionE2E3E4E7E8E9 then total else
    (p.luxuryWaterDailyMaxima.map (fun days => min total (2*days.sum))).getD total
  return (p.meeting.map (fun m => meetingDeduction m water)).getD water

def overseasFare (days : Nat) : ExpenseTrip :=
  {fare := ⟨true,11,12,days,false,false,false,false,false,1200⟩,foreignBetweenNonDomesticEndpoints := true}

def floatingConvention (sponsor : Bool) : BusinessMeeting :=
  {directlyRelatedToActiveBusiness := true,onShip := true,registeredUS := true,allPortsUSOrPossession := true,
   signedAndAttachedAttendeeProgramDaysHoursAndInformation := true,priorCruiseMeetingsForIndividual := 1100,
   signedAndAttachedSponsorScheduleHoursAttendedAndInformation := sponsor}

theorem attendance_and_foreign_allocation :
    travelDeduction false 2025 (overseasFare 2) = some 1200 ∧
    travelDeduction false 2025 (overseasFare 3) = some 900 ∧
    meetingDeduction (floatingConvention true) 1700 = 900 ∧
    meetingDeduction (floatingConvention false) 1700 = 0 :=
  by decide +kernel

inductive RecognitionProperty where
  | tangible | approvedLimitedSelection | moneyOrOpenGiftCard | excludedBenefitOrSecurities
  deriving Repr, DecidableEq, ToJson, FromJson

structure WorkerAward where
  cost : Nat := 0
  property : RecognitionProperty := .tangible
  meaningfulPresentation : Bool := false
  noLikelyCompensation : Bool := false
  safetyAward : Bool := false
  recipientsEarlierThisYear : Nat := 0
  eligibleEmployees : Nat := 0
  managementClericalAdministrativeOrProfessional : Bool := false
  completedYears : Nat := 0
  yearsSincePriorServiceAward : Option Nat := none
  writtenNondiscriminatoryPlan : Bool := false
  candidateNonNominalAwards : Nat := 0
  candidateAggregateCost : Nat := 0
  earlierNonqualifiedCost : Nat := 0
  earlierTotalCost : Nat := 0
  deriving Repr, ToJson, FromJson

def achievement (p : WorkerAward) :=
  [RecognitionProperty.tangible,.approvedLimitedSelection].contains p.property &&
    p.meaningfulPresentation && p.noLikelyCompensation &&
    if p.safetyAward then
      !p.managementClericalAdministrativeOrProfessional && p.eligibleEmployees > 0 &&
        10*p.recipientsEarlierThisYear ≤ p.eligibleEmployees
    else p.completedYears ≥ 5 && p.yearsSincePriorServiceAward.all (· ≥ 5)

def planAward (p : WorkerAward) :=
  achievement p && p.writtenNondiscriminatoryPlan && p.candidateNonNominalAwards > 0 &&
    p.candidateAggregateCost ≤ 400*p.candidateNonNominalAwards

/-- Remaining annual ceilings after earlier awards. An item
    outside §274(j) needs classification under other rules. -/
def awardDeduction (p : WorkerAward) : Option Nat := do
  guard (achievement p && p.earlierNonqualifiedCost ≤ p.earlierTotalCost &&
    (!p.writtenNondiscriminatoryPlan || (p.candidateNonNominalAwards > 0 && p.candidateAggregateCost ≥ p.cost)))
  let available := 1600-p.earlierTotalCost
  let losesPlan := p.candidateAggregateCost > 400*p.candidateNonNominalAwards
  let previous := if losesPlan then p.earlierTotalCost else p.earlierNonqualifiedCost
  return min p.cost (if planAward p then available else min available (400-previous))

def trainingAward (previous : Nat) : WorkerAward :=
  {cost := 900,meaningfulPresentation := true,noLikelyCompensation := true,
   safetyAward := true,eligibleEmployees := 80,recipientsEarlierThisYear := previous,
   writtenNondiscriminatoryPlan := true,candidateNonNominalAwards := 10,candidateAggregateCost := 4000,
   earlierNonqualifiedCost := 200,earlierTotalCost := 800}

theorem safety_ratio_and_average_limit :
    awardDeduction (trainingAward 8) = some 800 ∧ awardDeduction (trainingAward 9) = none ∧
    awardDeduction {trainingAward 8 with candidateAggregateCost := 4001} = some 0 ∧
    awardDeduction {trainingAward 8 with property := .moneyOrOpenGiftCard} = none :=
  by decide +kernel

inductive CostTreatment where
  | hospitality (expense : HospitalityExpense) | gift (gift : Overhead.Gift)
  | trip (trip : ExpenseTrip) | award (recognition : WorkerAward)
  | ordinaryClubDues (amount : Nat) | entertainmentFacility (amount : Nat) (exception : UseOfExpense)
  | qualifiedTransportation (amount : Nat) (exception : UseOfExpense)
  | commute (amount : Nat) (necessaryForSafety qualifiedBicycle : Bool)
  | listed (amount : Nat) (qualifiedNonpersonalVehicle : Bool)
  | independentDeduction (amount : Nat)
  deriving Repr, ToJson, FromJson

structure BusinessVoucher where
  year : Nat := 2025
  cost : CostTreatment
  otherwiseEligibleAndSeparateCostsVerified : Bool := false
  adequateRecordsCorroborationOrException : Bool := false
  partnershipOrSpousalGiftAggregationVerified : Bool := false
  deriving Repr, ToJson, FromJson

def needsProof274 : CostTreatment → Bool
  | .gift _ | .trip _ => true
  | .listed _ exempt => !exempt
  | _ => false

/-- A voucher covers an amount otherwise deductible under the
    relevant chapter provision, including any allocation to a
    qualified fringe and applicable benefit valuation. -/
def costAfter274 (ca : Bool) (x : BusinessVoucher) : Option Nat := do
  guard (x.otherwiseEligibleAndSeparateCostsVerified && (x.year == 2025 || (!ca && x.year == 2026)))
  if needsProof274 x.cost && !x.adequateRecordsCorroborationOrException then return 0
  match x.cost with
  | .hospitality q => mealDeduction ca x.year q
  | .trip t => travelDeduction ca x.year t
  | .gift g =>
    guard x.partnershipOrSpousalGiftAggregationVerified
    return Overhead.gift g
  | .award p => awardDeduction p
  | .ordinaryClubDues _ => return 0
  | .entertainmentFacility n ex =>
    return if meetingException ex then n else fullHospitalityException ex n
  | .qualifiedTransportation n ex =>
    if ca then return n
    return if [2,7,8].contains (expressException ex) then fullHospitalityException ex n else 0
  | .commute n safety bike =>
    return Overhead.permitted ca (.commuteAtEmployerExpense (safety || (bike && x.year == 2025)) n)
  | .listed n _ | .independentDeduction n => return n

def verifiedVoucher (c : CostTreatment) : BusinessVoucher := ⟨2025,c,true,true,true⟩
def cyclingBenefit := verifiedVoucher (.commute 180 false true)

theorem commuting_and_recipient_limits :
    costAfter274 false cyclingBenefit = some 180 ∧
    costAfter274 false {cyclingBenefit with year := 2026} = some 0 ∧
    costAfter274 true (verifiedVoucher (.commute 180 false false)) = some 180 ∧
    costAfter274 false (verifiedVoucher (.gift ⟨22,14,false,false,4⟩)) = some 7 ∧
    costAfter274 false (verifiedVoucher (.gift ⟨25,4,true,false,4⟩)) = some 8 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
