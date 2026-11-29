import TaxLaw.ExemptionAudits
namespace TaxLaw.ParcelClaims
open SourceReading Procedure Merchants Lean
/-- A field denotes evidence reviewed without retaining its contents.
    Evidence completeness here is only for the listed requirements. -/
inductive Affidavit where
 | church | cemetery | college | exhibition | welfare | veteransOrganization
 | library | museum | aircraft | publicSchool | documentedVessel | tribal | religious
 deriving DecidableEq,Repr,ToJson,FromJson
inductive Field where
 | solelyWorshipBuildingAndEquipment | landNecessary | burialOrCareOnly | notForProfit
 | collegiate | institutionalGrounds | solelyEducational | allExhibitionDescriptions
 | qualifyingUse | validClearance | feesDisclosure | businessDisclosure | publicAccess
 | propertyAndOwnerConditions | ownerAndSchoolAndExclusiveUse | agreementTerms | copy
 | solelyReligious | exclusivelyReligiousOwner | noInurement | prescribedFacts
 deriving DecidableEq,Repr,ToJson,FromJson
def required (written : Bool) : Affidavit → List Field
 | .church => [.solelyWorshipBuildingAndEquipment,.landNecessary]
 | .cemetery => [.burialOrCareOnly,.notForProfit]
 | .college => [.collegiate,.notForProfit,.institutionalGrounds,.solelyEducational]
 | .exhibition => [.allExhibitionDescriptions]
 | .welfare | .veteransOrganization => [.qualifyingUse,.validClearance]
 | .library => [.publicAccess,.feesDisclosure,.businessDisclosure]
 | .museum => [.feesDisclosure,.businessDisclosure]
 | .aircraft => [.propertyAndOwnerConditions]
 | .publicSchool => [.ownerAndSchoolAndExclusiveUse,.agreementTerms] ++ if written then [.copy] else []
 | .religious => [.solelyReligious,.landNecessary,.exclusivelyReligiousOwner,.notForProfit,.noInurement]
 | _ => [.prescribedFacts]
def missing (kind : Affidavit) (written : Bool) (supplied : List Field) :=
 (required written kind).filter (fun f => !supplied.contains f)
theorem missing_copy (fs : List Field) :
 Field.copy ∈ missing .publicSchool true fs ↔ Field.copy ∉ fs := by
 simp [missing,required]
def form (kind : Affidavit) := onFacts (fun p : Bool × List Field => missing kind p.1 p.2)
def clearance (issued boardFoundNoLongerQualifies : Bool) := issued && !boardFoundNoLongerQualifies
def noCemeteryForm (q : Bool × Bool × Bool × Bool) :=
 let (unincorporated,assessorUnableToIdentifyAuthority,pre1900ResidentUse,noMoreInterments) := q
 unincorporated && assessorUnableToIdentifyAuthority && pre1900ResidentUse && noMoreInterments
def leaseShortcut (q : Bool × Bool × Nat × Bool × Bool) :=
 let (designatedLeaseQualifyingUse,nominalAcquisitionOption,daysFromLaterStart,allRequestedInformation,optionChanged) := q
 let initial := designatedLeaseQualifyingUse && nominalAcquisitionOption && daysFromLaterStart≤120 && allRequestedInformation
 (initial,initial && !optionChanged)
theorem changed_option (a b c : Bool) (n : Nat) : (leaseShortcut (a,b,n,c,true)).2 = false := by
 simp [leaseShortcut]
def recorded (q : Bool × Bool × Bool × Bool × Bool × Bool) :=
 let (veteran,shownRecordedOnLien,unrecordedContractShown,affidavitPurchaseAndTax,
       eligiblePublicLandWaterOrSeparateImprovements,requiredCopyOrStatementCurrent) := q
 shownRecordedOnLien || if veteran then unrecordedContractShown && affidavitPurchaseAndTax
   else eligiblePublicLandWaterOrSeparateImprovements && requiredCopyOrStatementCurrent
def leasedUse : Article "CA:251" :=
  ⟨onFacts leaseShortcut⟩
def annualForms : Article "CA:254" :=
  ⟨onFacts (fun q : Affidavit × Bool =>
    let (typeOfForm,overridingException) := q
    typeOfForm != Affidavit.religious && !overridingException)⟩
def waterfowl : Article "CA:254.2" :=
  ⟨direct (fun p : Bool × Bool => p.1 && p.2)
    (fun (_federalOwner,_qualifyingMigratoryWaterfowlUse) => "Exempt without affidavit.")⟩
def approvalBar : Article "CA:254.5" :=
  ⟨onFacts (fun x : Bool × Bool × Bool =>
    let (issued,boardDisqualified,writtenFinancialsRequest) := x
    (!clearance issued boardDisqualified,writtenFinancialsRequest))⟩
def certificate : Article "CA:254.6" :=
  ⟨onFacts (fun q : Bool × Bool => clearance q.1 q.2)⟩
def churchDeclaration : Article "CA:256" :=
  ⟨form .church⟩
def cemeteryDeclaration : Article "CA:256.5" :=
  ⟨form .cemetery⟩
def religiousDeclaration : Article "CA:257" :=
  ⟨form .religious⟩
def collegeDeclaration : Article "CA:258" :=
  ⟨form .college⟩
def exhibitionDeclaration : Article "CA:259" :=
  ⟨form .exhibition⟩
def welfareDeclaration : Article "CA:259.5" :=
  ⟨form .welfare⟩
def veteransOrganizationDeclaration : Article "CA:259.7" :=
  ⟨form .veteransOrganization⟩
def libraryDeclaration : Article "CA:259.8" :=
  ⟨form .library⟩
def museumDeclaration : Article "CA:259.9" :=
  ⟨form .museum⟩
def publicSchoolDeclaration : Article "CA:259.10" :=
  ⟨form .publicSchool⟩
def aircraftDeclaration : Article "CA:259.11" :=
  ⟨form .aircraft⟩
def cemeteryCard : Article "CA:256.6" :=
  ⟨ifInScope "Nonreturn of the annual card is not waiver and may result in onsite verification."⟩
def oldCemetery : Article "CA:256.7" :=
  ⟨direct noCemeteryForm (fun _ => "Exempt without affidavit. Apply statutory cancellation.")⟩
def religiousNotice : Article "CA:257.1" :=
  ⟨ifInScope "To prior recipients assessor mails annual notice with return card before lien date."⟩
def waived : Article "CA:260" :=
  ⟨onFacts (fun q : Bool × Bool => let (requiredProcedureFailed,applicableOverridingRelief) := q
    requiredProcedureFailed && !applicableOverridingRelief)⟩
def titleEvidence : Article "CA:261" :=
  ⟨onFacts recorded⟩
end TaxLaw.ParcelClaims
