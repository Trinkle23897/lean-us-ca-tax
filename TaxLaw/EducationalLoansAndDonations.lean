import TaxLaw.TaxableRemainder
import TaxLaw.LoanExempt
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Shops
deriving instance Repr,ToJson,FromJson for Loan,Lend

def eligibleCourse (x : Lend) := x.byRetailer && x.program != .other
def firstTaxableDay (x : Lend) :=
 x.otherUseBesidesSaleRetentionDemoDisplay.map fun d => (d.stamp,x.retailerCost)

def classroomUse (x : Lend) :=
 if eligibleCourse x && x.otherUseBesidesSaleRetentionDemoDisplay.all (·.valid)
 then some (firstTaxableDay x) else none

theorem loans_and_own_use (x : Lend) (v : Option (Nat × Nat)) :
 classroomUse x=some v ↔
 x.byRetailer ∧ x.program≠.other ∧
    ((x.otherUseBesidesSaleRetentionDemoDisplay=none ∧ v=none) ∨
     ∃ d, x.otherUseBesidesSaleRetentionDemoDisplay=some d ∧ d.valid ∧ v=some (d.stamp,x.retailerCost)) := by
 cases d : x.otherUseBesidesSaleRetentionDemoDisplay <;>
 simp [classroomUse,eligibleCourse,firstTaxableDay,d] <;> grind

structure PatientDonation where
 date : California.Date
 medicineAndLicensedRetailer : Bool
 recipientQualifiedPatientWithValidRecommendation : Bool
 recipientPatientOrCaregiverWithValidCard : Bool
 directDonationFromStock : Bool
 receivedFromAnotherLicenseeForDonation : Bool
 retailerToDonorPrescribedWrittenCertificate : Bool
 donorAcceptsInGoodFaith : Bool
 subsequentNonqualifyingUseByLicensee : Bool
 ownPurchaseCostOfSimilarProduct : Nat
 deriving Repr,ToJson,FromJson

/-! Direct retail inventory donation and transfer from a distinct
licensee for onward donation. The latter requires the licensee's
written assurance. The facts include the requisite direct-donation
records when stock is donated. -/
def qualifyingPatient (x : PatientDonation) :=
 x.recipientQualifiedPatientWithValidRecommendation || x.recipientPatientOrCaregiverWithValidCard
def onwardDocument (x : PatientDonation) :=
 x.receivedFromAnotherLicenseeForDonation && x.retailerToDonorPrescribedWrittenCertificate
def patientProgram (x : PatientDonation) :=
 x.date.valid && 2025≤x.date.year && x.date.year<2030 &&
 x.medicineAndLicensedRetailer && qualifyingPatient x &&
 (x.directDonationFromStock != x.receivedFromAnotherLicenseeForDonation)

structure DonationStatus where
 useExemptAtTransfer : Bool
 donorRelievedByCertificate : Bool
 donorMinimumYearsToKeepCopy : Nat
 liableForSimilarGoodsBasisAndSubjectToSuspension : Option Nat
 deriving Repr,DecidableEq,ToJson

def patientStatus (x : PatientDonation) : DonationStatus :=
 ⟨x.directDonationFromStock || onwardDocument x,onwardDocument x && x.donorAcceptsInGoodFaith,
    if onwardDocument x then 7 else 0,
    if x.subsequentNonqualifyingUseByLicensee then some x.ownPurchaseCostOfSimilarProduct else none⟩

def donatedMedicine (x : PatientDonation) :=
 if patientProgram x then some (patientStatus x) else none

theorem donation_and_diversion (x : PatientDonation) (v : DonationStatus) :
 donatedMedicine x=some v ↔ patientProgram x ∧
 (v.useExemptAtTransfer ↔ x.directDonationFromStock ∨ onwardDocument x) ∧
 (v.donorRelievedByCertificate ↔ x.donorAcceptsInGoodFaith ∧ onwardDocument x) ∧
 v.donorMinimumYearsToKeepCopy=(if onwardDocument x then 7 else 0) ∧
 v.liableForSimilarGoodsBasisAndSubjectToSuspension=
   (if x.subsequentNonqualifyingUseByLicensee then some x.ownPurchaseCostOfSimilarProduct else none) := by
 cases v;simp [donatedMedicine,patientStatus];grind

def noChargePatient (different : Bool) : PatientDonation :=
 ⟨⟨2025,10,3⟩,true,true,false,false,true,true,true,different,7000⟩
end TaxLaw.SaleExemptionsLaw
