import TaxLaw.ReviewEvidence
import TaxLaw.PostponedForms
import TaxLaw.CountyRollExemptions

namespace TaxLaw.PropertyEvidence
open Lean CodeConstructionLaw ReviewEvidence
open California (Date)

structure ApplicationDate where
  calendar : Postponement.Postmark
  controllerAcceptedAsTimely : Option Bool
  deriving Repr, ToJson, FromJson

def timing (x : ApplicationDate) : List (Norm Effect) :=
  let y := x.calendar.start
  let inPackage := y == 2025 || y == 2026
  let f := Postponement.file x.calendar
  let known := f != .review
  let regular := f == .onTime || f == .controllerExtension
  [clause (!known) False (.missing "Valid filing calendar and next business day."),
   clause known False (.finding "Within statutory window or approved extension" regular),
   clause (inPackage && known) False (.finding "Within SCO window or approved extension"
     (regular || f == .instructionsDiffer)),
   clause (f == .instructionsDiffer) False (.conflict "SCO includes October 1. The statute begins after that day."),
   clause (known && x.controllerAcceptedAsTimely.isSome) False
     (.finding "Controller accepted this filing as timely" (x.controllerAcceptedAsTimely.getD false))]

def octoberCase : ApplicationDate := ⟨⟨2026,⟨2026,10,1⟩,[],none⟩,none⟩

theorem opening_day (p : Postponement.Postmark)
    (h : Postponement.file p = .instructionsDiffer) :
    (p.start = 2025 ∨ p.start = 2026) ∧ p.filed = Postponement.october p.start := by
  unfold Postponement.file at h
  grind

structure Cooperative where
  verified20630_5 : Bool
  claimantSigned : Bool
  corporateOfficerExecuted : Bool
  recognizesLeaseAssignmentAndStockPledge : Bool
  setsOutRightsAndDutiesOfAllThree : Bool
  prescribedFormAndTerms : Bool
  authorizedOfficerSignedShareAndCalculation : Bool
  otherRequiredSecurityCreatedAndPerfected : Bool
  noticeAndDocumentsMailedToController : Bool
  deriving Repr, ToJson, FromJson

def agreement (x : Cooperative) :=
  x.claimantSigned && x.corporateOfficerExecuted && x.recognizesLeaseAssignmentAndStockPledge &&
    x.setsOutRightsAndDutiesOfAllThree && x.prescribedFormAndTerms

def cooperative (x : Cooperative) : List (Norm Effect) :=
  [clause x.verified20630_5 False (.duty "Controller mails the election notice and explains required accompanying documents."),
   clause x.verified20630_5 False (.finding "Recognition agreement satisfies §20630(b)(2)" (agreement x)),
   clause x.verified20630_5 False (.finding "Complete packet mailed under §20630(b)"
     (agreement x && x.authorizedOfficerSignedShareAndCalculation &&
       x.otherRequiredSecurityCreatedAndPerfected && x.noticeAndDocumentsMailedToController))]

def signed : Cooperative := ⟨true,true,true,true,true,true,true,true,true⟩

theorem both_signatures (x : Cooperative) (h : agreement x) :
    x.claimantSigned ∧ x.corporateOfficerExecuted := by
  simp [agreement] at h
  grind

structure Security where
  createsInterestForState : Bool
  allApplicableConsents : Bool
  legalPropertyDescription : Bool
  lessThanEntireOwnership : Bool
  entireParcelAcquisitionRecordCited : Bool
  copyRecordedInPropertyCounty : Bool
  recordationDate : Option Date
  deriving Repr, ToJson, FromJson

def complete (s : Security) :=
  s.allApplicableConsents && s.legalPropertyDescription &&
    (!s.lessThanEntireOwnership || s.entireParcelAcquisitionRecordCited)

def security (s : Security) : List (Norm Effect) :=
  let recorded := s.copyRecordedInPropertyCounty && s.recordationDate.any Date.valid
  [clause s.createsInterestForState False (.duty "Record a copy with the county recorder where the property lies."),
   clause s.createsInterestForState False (.finding "Instrument includes the required consents and description" (complete s)),
   clause (s.createsInterestForState && !recorded) False (.missing "Recordation in the property's county and its date."),
   clause (s.createsInterestForState && recorded) (!complete s)
      (.date (s.recordationDate.getD ⟨0,0,0⟩))]

def parcel : Security := ⟨true,true,true,true,true,true,some ⟨2026,1,8⟩⟩

theorem record_reference :
    !complete {parcel with entireParcelAcquisitionRecordCited := false} ∧
    complete {parcel with entireParcelAcquisitionRecordCited := false, lessThanEntireOwnership := false} ∧
    ((security parcel).map judge)[3]? = some (.enacted (.date ⟨2026,1,8⟩)) := by decide +kernel

/-- The claimant must demonstrate commencement of the process. -/
structure Reconstruction where
  claim : ParcelClaims.Restoration
  disasterBegan : Date
  demonstratedProcessBeginning : Option Date
  factsThrough : Date
  deriving Repr, ToJson, FromJson

def commenced (x : Reconstruction) : Option Bool :=
  match x.demonstratedProcessBeginning with
  | some d => some (d.stamp ≤ 20331231)
  | none => if x.factsThrough.stamp > 20331231 then some false else none

def fire (x : Reconstruction) : List (Norm Effect) :=
  let pre := ParcelClaims.preliminary x.claim
  let valid := x.disasterBegan.valid && x.disasterBegan.year == x.claim.year &&
    x.factsThrough.valid && x.disasterBegan.stamp ≤ x.factsThrough.stamp &&
    x.demonstratedProcessBeginning.all (fun d => d.valid && x.disasterBegan.stamp ≤ d.stamp &&
      d.stamp ≤ x.factsThrough.stamp)
  let b := commenced x
  let inconsistent := !valid || (b.isSome && x.claim.beginningByDeadline.isSome && b != x.claim.beginningByDeadline)
  [clause True False (.finding "Fire, use, lien, ownership, viable intent and annual progress conditions" pre),
   clause (pre && inconsistent) False (.conflict "Chronology or earlier commencement finding."),
   clause (pre && !inconsistent && b.isNone) False (.missing "Demonstrated start of the reconstruction process by December 31, 2033."),
   clause (pre && !inconsistent && b.isSome) (b == some false)
     (.right "Property deemed exclusively used for its prior exempt purpose.")]

def rebuilt : Reconstruction :=
  ⟨IncomeDeductionsLaw.rebuildEaton 2033 none,⟨2025,1,7⟩,some ⟨2033,12,31⟩,⟨2034,1,2⟩⟩

theorem distinct_lien_and_start_dates :
    commenced rebuilt = some true ∧
    ((fire {rebuilt with demonstratedProcessBeginning := some ⟨2034,1,1⟩}).map judge)[3]? = some .excepted ∧
    ((fire {rebuilt with claim := IncomeDeductionsLaw.rebuildEaton 2034 none}).map judge)[3]? = some .unmet :=
  by decide +kernel

end TaxLaw.PropertyEvidence
