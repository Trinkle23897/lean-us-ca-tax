import TaxLaw.ShopNotice
namespace TaxLaw.Merchants
open Procedure SourceReading

structure Volunteer where
  q : Date
  here : Bool
  priorRegistration : Bool
  previouslyContactedAsSpecified : Bool
  departmentFindsReasonableNotNegligentDisregardOrEvasion : Bool
  cause : Cause
def fresh (x : Volunteer) :=
  !x.priorRegistration && !x.previouslyContactedAsSpecified &&
    x.departmentFindsReasonableNotNegligentDisregardOrEvasion
def shortTime (x : Volunteer) := months (quarterDue x.q) 36
structure Retail where
  first : Volunteer
  registeredVoluntarily : Bool
  engaged6203 : Bool
  fraud : Bool
def shopVoluntary : Article "CA:6487.05" :=
  ⟨direct (fun x : Retail => fresh x.first && !x.first.here && x.registeredVoluntarily &&
    x.engaged6203 && !x.fraud)
    (fun x => (shortTime x.first,excused x.first.cause,filingOutstanding x.first.cause,
               "shall relieve if found"))⟩
structure Purchaser where
  first : Volunteer
  voluntarilyFilesIndividualForHereBoughtOutside : Bool
  previousIndividualOrIncomeTaxUseReport : Bool
  retailerEngagedHere : Bool
  vehicleVesselOrAircraft : Bool
  reliefCauseOrBeyondFound : Bool
def buyerVoluntary : Article "CA:6487.06" :=
  ⟨direct (fun x : Purchaser => fresh x.first && x.first.here &&
    x.voluntarilyFilesIndividualForHereBoughtOutside && !x.previousIndividualOrIncomeTaxUseReport &&
    !x.retailerEngagedHere && !x.vehicleVesselOrAircraft)
    (fun x => (shortTime x.first,x.reliefCauseOrBeyondFound,filingOutstanding x.first.cause,
               "may relieve if found"))⟩
structure Stored where
  registeredBeforeDec2018 : Bool
  filingOrPaymentBeforeContact : Bool
  voluntaryRegistrationAllReturnsWithin90DaysOfAct : Bool
  timelyPaidInFull : Bool
  appliesAndFinallyPaysUnderAgreement : Option Date
  soleNexusFacilitationForDeliveryHereAndInventoryStoredHere : Bool
  sale : Date
def earlySeller (x : Stored) :=
  !x.registeredBeforeDec2018 && !x.filingOrPaymentBeforeContact &&
  x.voluntaryRegistrationAllReturnsWithin90DaysOfAct &&
  (x.timelyPaidInFull || x.appliesAndFinallyPaysUnderAgreement.any (fun d => d.stamp ≤ 20211231)) &&
  x.soleNexusFacilitationForDeliveryHereAndInventoryStoredHere
def firstMarket : Article "CA:6487.07" :=
  ⟨direct earlySeller (fun x =>
    let reachable := decide (x.sale.stamp ≥ 20160401)
    (reachable,reachable && x.sale.stamp ≤ 20190331))⟩
structure Former where
  recordedNaturalGeneralPartner : Bool
  withdrewCreatingNewPersonWithoutNotification : Bool
  fraudOrIntentOrRetainedSuccessorCorporateOwnership : Bool
  changeOn : Date
  noticeUnderCoveredSectionPeriodBegan : Option Date
  unpaidSelfAssessmentDue : Option Date
def consequences (x : Former) :=
  let k := quarterDue x.changeOn
  (if x.noticeUnderCoveredSectionPeriodBegan.any (fun d => d.stamp > x.changeOn.stamp)
    then some (months k 48) else none,
   x.unpaidSelfAssessmentDue.any (fun d => d.stamp ≥ (months k 36).stamp))
def partner : Article "CA:6487.2" :=
  ⟨direct (fun x => x.recordedNaturalGeneralPartner && x.withdrewCreatingNewPersonWithoutNotification &&
     !x.fraudOrIntentOrRetainedSuccessorCorporateOwnership) consequences⟩
end TaxLaw.Merchants
