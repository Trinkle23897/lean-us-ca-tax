import TaxLaw.VehiclesCrossingStateLines
import TaxLaw.Premises
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Permits
open California (Date)
deriving instance Repr,ToJson,FromJson for Application,Hearing,FinalDebt,Respond,Feed,Flowers,Event,Trucks

structure Applicant where
   application : Application
   seeksToSellHereAndNoPermitException : Bool
   boardProvidedForm : Bool
   renewalOrIssuanceAfterPriorSuspensionOrRevocation : Bool
   changedAddressOfExistingPermitWithRequiredNotice : Bool
   deriving Repr,ToJson,FromJson

structure Licensing where
   applicationsRequired : Nat
   approvedElectronicMediaAllowed : Bool
   mustOutlineMisuseAndPenaltiesInWriting : Bool
   permitsRequiredToBeIssued : Nat
   nonassignableNamedSellerDesignatedPlaceAndConspicuousDisplay : Bool
   mayReissueWithoutApplication : Bool
   priorActionFeeDollars : Nat
   deriving Repr,ToJson,DecidableEq

def licensing (q : Applicant) : Licensing :=
   ⟨if q.seeksToSellHereAndNoPermitException then q.application.distinctPlaces else 0,
    true,q.boardProvidedForm,
    if q.seeksToSellHereAndNoPermitException then issue q.application else 0,
    true,q.changedAddressOfExistingPermitWithRequiredNotice,
    if q.renewalOrIssuanceAfterPriorSuspensionOrRevocation then 100 else 0⟩

def conditionsForIssuance (p : Application) :=
    p.prescribedAuthenticatedIdentifyingActiveApplication && p.security6701 && p.informedOf6072And6094_5 &&
     (!p.formerRevocation || p.agencySatisfiedWithFutureCompliance) && !p.validDiscretionaryRefusal

theorem permits_by_person_and_place (q : Applicant) (v : Licensing) :
   some (licensing q)=some v ↔
    v.applicationsRequired=(if q.seeksToSellHereAndNoPermitException then q.application.distinctPlaces else 0) ∧
    v.approvedElectronicMediaAllowed ∧
    v.mustOutlineMisuseAndPenaltiesInWriting=q.boardProvidedForm ∧
    v.permitsRequiredToBeIssued=(if conditionsForIssuance q.application then v.applicationsRequired else 0) ∧
    v.nonassignableNamedSellerDesignatedPlaceAndConspicuousDisplay ∧
    v.mayReissueWithoutApplication=q.changedAddressOfExistingPermitWithRequiredNotice ∧
    v.priorActionFeeDollars=(if q.renewalOrIssuanceAfterPriorSuspensionOrRevocation then 100 else 0) := by
    cases v; simp [licensing,issue,conditionsForIssuance];grind

structure LocalApplicant where
    intendsToSellInJurisdiction : Bool
    hasSellerPermitAccountNumber : Bool
    governmentCollectedInformation : Bool
    boardReceivedDay : Option Nat
    additionalInformationRequired : Bool
    deriving Repr,ToJson,FromJson

structure DutiesOfLocality where
    canRequireAccountNumber : Bool
    mayCollect : Bool
    mustTransmitInPrescribedFormat : Bool
    applicationAndNoticesIncluding7209 : Bool
    determinationDueDay : Option Nat
    mustConsultAndStandardize : Bool
    localCollectionOrTransmissionFeePermitted : Bool
    deriving Repr,ToJson,DecidableEq

/-- The deadline applies to the determination. Send the notice of
    receipt and a copy of both back to the originating jurisdiction. -/
def collected (s : LocalApplicant) :=
    s.intendsToSellInJurisdiction && s.governmentCollectedInformation

def decisionDue (s : LocalApplicant) :=
    if collected s then s.boardReceivedDay.map (fun d=>d+if s.additionalInformationRequired then 120 else 30)
    else none

def municipal (x : LocalApplicant) : DutiesOfLocality :=
    ⟨x.intendsToSellInJurisdiction && x.hasSellerPermitAccountNumber,x.intendsToSellInJurisdiction,
      collected x,(decisionDue x).isSome,decisionDue x,true,false⟩

theorem locality_and_receipt (x : LocalApplicant) (v : DutiesOfLocality) :
   some (municipal x)=some v ↔
    (v.canRequireAccountNumber ↔ x.intendsToSellInJurisdiction ∧ x.hasSellerPermitAccountNumber) ∧
    v.mayCollect=x.intendsToSellInJurisdiction ∧ v.mustTransmitInPrescribedFormat=collected x ∧
    (v.applicationAndNoticesIncluding7209 ↔ collected x ∧ x.boardReceivedDay.isSome) ∧
    v.determinationDueDay=decisionDue x ∧
    v.mustConsultAndStandardize ∧ ¬v.localCollectionOrTransmissionFeePermitted := by
    cases v; cases h : x.boardReceivedDay <;> cases t : collected x <;>
       simp [municipal,decisionDue,h,t] <;> grind

theorem municipal_time_limits (x : LocalApplicant) (d : Nat)
      (h : x.boardReceivedDay=some d) (k : collected x) :
    decisionDue x = some (if x.additionalInformationRequired then d+120 else d+30) := by
    simp [decisionDue,h,k];split <;> rfl

def twoLocations (warned : Bool) : Applicant :=
    ⟨⟨2,true,true,warned,true,true,false⟩,true,true,true,true⟩
def town (incomplete : Bool) : LocalApplicant := ⟨true,true,true,some 47,incomplete⟩
end TaxLaw.RetailTransactionsLaw
