import TaxLaw.ExciseWaivers
namespace TaxLaw.AlcoholLaw
open SourceReading Procedure Merchants Lean
open Proceedings (stated offense)
-- Printed ceilings only on offenses whose factual and mental elements
-- are established. Alternative or general Title 18 limits require review.
inductive ChapterDuty where
 | spiritsDocument | wineRequirement | brewerRecords | other
 deriving DecidableEq
def penalty (k : ChapterDuty) (fraud : Bool) : Option Proceedings.Printed :=
 if k==.other then none else
 some (if fraud then stated (if k==.spiritsDocument then 10000 else 5000) 60
        else stated 1000 12)
def recordsCrime (k : ChapterDuty) :=
  direct (fun q : ChapterDuty × Bool => q.1==k) (fun q => penalty k q.2)
theorem other_unauthorized (f : Bool) : penalty .other f = none := by simp [penalty]
def refundSeizure (q : Date × Date × Bool × Bool × Nat) :=
 let (destroyed,filed,noViolation,withoutConsentOrKnowledge,interestValue) := q
 if (noViolation || withoutConsentOrKnowledge) && filed.stamp≥destroyed.stamp &&
      filed.stamp≤(months destroyed 12).stamp then some interestValue else none
def intentional (fine months : Nat) :=
 direct (fun p : Bool × Bool => p.1 && p.2)
   (fun (_offense,_requisiteMentalState) => stated fine months)
def relinquish (fine term : Nat) (statutoryForfeit : String) :=
 direct (fun allElements : Bool => allElements)
    (fun _ => (stated fine term,statutoryForfeit))
def forfeited (paidRemaining promptRemoval returned5215 : Bool) :=
 paidRemaining && !promptRemoval && !returned5215
theorem return_not_forfeit (paid b : Bool) : forfeited paid b true=false := by simp [forfeited]
def plusFiveCents (dueDollars paidTimely : Nat) := 5*(dueDollars-paidTimely)
theorem timely (tax paid : Nat) (h : paid≥tax) : plusFiveCents tax paid=0 := by
 unfold plusFiveCents; omega
def unregistered : Article "US:5601" :=
  ⟨direct (fun p : Bool × Bool => p.1 && !p.2)
    (fun (_obligated5179,_registered) => stated 10000 60)⟩
def distillerFraud : Article "US:5602" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1)
    (fun (_distiller,_fraudAttemptOrIntent,attorneyGeneralWrittenPermission) =>
     (stated 10000 60, "Prerequisite to discontinuance", attorneyGeneralWrittenPermission))⟩
def returns51 : Article "US:5603" :=
  ⟨recordsCrime .spiritsDocument⟩
def marksAndIdentity : Article "US:5604" :=
  ⟨offense 10000 60⟩
def reportingWillful : Article "US:5605" :=
  ⟨intentional 1000 24⟩
def containersAndPermits : Article "US:5606" :=
  ⟨offense 1000 12⟩
def prohibitedDealings : Article "US:5607" :=
  ⟨relinquish 10000 60 "Covered personal property forfeited."⟩
def falseDrawback : Article "US:5608" :=
  ⟨relinquish 5000 36 "Specified ship or relanded spirits and property forfeited."⟩
def destructionReimbursement : Article "US:5609" :=
  ⟨onFacts refundSeizure⟩
def condemnation : Article "US:5610" :=
  ⟨Construction.binds "Auction or other disposition directed by court of forfeiture."⟩
def receiver : Article "US:5611" :=
  ⟨direct (fun q : Bool × Nat × Nat × Nat × Bool =>
     q.1 && q.2.1==3 && q.2.2.1≤q.2.2.2.1 && q.2.2.2.2)
   (fun (_eligibleSeizure,_courtAppraisers,_value,_security,_corporateSuretyApprovedInOpenCourt) =>
     "Discretionary prejudgment release to court-appointed receiver.")⟩
def onPremises : Article "US:5612" :=
  ⟨onFacts (fun q : Bool × Bool × Bool => forfeited q.1 q.2.1 q.2.2)⟩
def noncompliant : Article "US:5613" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (_mandatoryPackageIdentificationMissingOrNoncompliant,_mandatoryClosureNoncompliant) => "Spirits forfeited to US.")⟩
def burden : Article "US:5614" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (_seizedOutsideQualifiedPlaceOrTransit,_insideButSpecifiedNoncompliance) =>
        "Claimant must prove absence of fraud and compliance with tax-payment law.")⟩
def specifiedProperty : Article "US:5615" :=
  ⟨Construction.binds "Forfeit property enumerated for established statutory category to United States."⟩
def wineFraud : Article "US:5661" :=
  ⟨recordsCrime .wineRequirement⟩
def alteredMeaning : Article "US:5662" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_materialAlterationOnRequiredLabel,_authorized) => stated 1000 12)⟩
def commonPunishment : Article "US:5663" :=
  ⟨Checkoff.shortName "Part IV common penalties apply also to wine."⟩
def beerFraud : Article "US:5671" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (_evadedOrAttempted5051Tax,_fraudulentRecordFailure) => (penalty .brewerRecords true,"Statutory forfeiture."))⟩
def brewerFailure : Article "US:5672" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_specifiedBrewerBreach,_intentToDefraud) => penalty .brewerRecords false)⟩
def premisesInterest : Article "US:5673" :=
  ⟨grant "For flagrant willful fraudulent taxable removal and knowing participation, forfeit covered interest by district court in rem action."⟩
def unauthorizedProduction : Article "US:5674" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && !q.2.1 && !q.2.2)
    (fun (_beerProduced,_qualifiedBrewery,_section5053eExempt) => stated 1000 12)⟩
def dealerLabel : Article "US:5675" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && !q.2.1)
    (fun (_intentionalViolation,_ownerOrAuthorizedAgent,containers) => 50*containers)⟩
def sign : Article "US:5681" :=
  ⟨offense 1000 12⟩
def unauthorizedEntryOrDamage : Article "US:5682" :=
  ⟨offense 5000 36⟩
def brandOffense : Article "US:5683" :=
  ⟨relinquish 1000 12 "Affected alcoholic goods forfeited."⟩
def unpaidAdditional : Article "US:5684" :=
  ⟨onFacts (fun q : Nat × Nat => plusFiveCents q.1 q.2)⟩
def aggravation : Article "US:5685" :=
  ⟨offense 5000 120⟩
def propertyIntentOrUse : Article "US:5686" :=
  ⟨offense 5000 12⟩
def residual : Article "US:5687" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_violation,_specificCriminalPenalty) => stated 1000 12)⟩
def courtSale : Article "US:5688" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_spiritsCourtSaleOrDistraint,_excepted5243) => "Taxable. Buyer must pay immediately before taking possession.")⟩
def individualDuty : Article "US:5690" :=
  ⟨onFacts (fun q : Bool × Bool =>
     let (identifiedOfficerEmployeeOrPartner,dutyToPerform) := q
     identifiedOfficerEmployeeOrPartner && dutyToPerform)⟩
end TaxLaw.AlcoholLaw
