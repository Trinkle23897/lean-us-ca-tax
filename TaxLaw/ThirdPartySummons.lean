import TaxLaw.SoftwareRecords
namespace TaxLaw.Examination
open SourceReading Procedure Merchants Lean
inductive ExceptionHere where
  | taxpayerOrOfficerEmployee | recordExistence | accountIdentityAlone
  | collectionAssessmentOrJudgment | collectionTransfereeFiduciary
  | criminalInvestigatorNonRecordkeeper | unidentifiedUnderF | courtUnderG
  deriving Repr, DecidableEq, ToJson, FromJson
structure RequiredRecords where
  summons : Date
  delivered : Date
  serviceByAttestedHandOrAbode : Bool
  thirdPartyRecordKeeper : Bool
  registeredOrCertifiedToLastKnown : Bool
  DOJReferralEffectiveForPersonChapterAndPeriod : Bool
  reasonableAndNecessary : Bool
  previouslyInspectedYear : Bool
  additionalRequestedOrWrittenNeedAfterInvestigation : Bool
  identifiedAnotherSubject : Bool
  noticeException : Option ExceptionHere
  noticeWithCopyRightsAndProperMethod : Option Date
  daySetAndTestedForRecords : Date
  petitionToQuash : Option Date
  bothCopiesByRequiredMail : Option Date
  judicialPermissionOrComplainantConsent : Bool
  exceptionScopeOrdinarySummonsAndCalendarChecked : Bool
  deriving Repr, ToJson, FromJson
def properService (x : RequiredRecords) :=
  x.serviceByAttestedHandOrAbode || (x.thirdPartyRecordKeeper && x.registeredOrCertifiedToLastKnown)
def appearance (x : RequiredRecords) :=
 x.reasonableAndNecessary && (add 10 x.summons).stamp ≤ x.daySetAndTestedForRecords.stamp &&
 (!x.previouslyInspectedYear || x.additionalRequestedOrWrittenNeedAfterInvestigation)
def needThird (x : RequiredRecords) :=
  x.identifiedAnotherSubject && x.noticeException.isNone
def filedBy (last : Date) (file : Option Date) := file.any (fun d => d.stamp ≤ last.stamp)
structure SummonsResult where
  issuanceBarDuringReferral : Bool
  ordinaryService : Bool
  satisfiesAppearanceRequirements : Bool
  thirdNoticeRequired : Bool
  noticeTimelyHere : Option Bool
  nominalLastToSeekQuash : Option Date
  completedContestInTime : Bool
  earlyOrPetitionBarToExamination : Option Bool
  deriving Repr, ToJson, DecidableEq
def summoned (x : RequiredRecords) : SummonsResult :=
 let needed := needThird x
 let d := x.daySetAndTestedForRecords
 let common : SummonsResult :=
   ⟨x.DOJReferralEffectiveForPersonChapterAndPeriod,properService x,appearance x,needed,none,none,false,none⟩
 if !needed then common else
 match x.noticeWithCopyRightsAndProperMethod with
 | none => {common with noticeTimelyHere := some false}
 | some n =>
   let ok := n.stamp ≤ (add 3 x.delivered).stamp && (add 23 n).stamp ≤ d.stamp
   let due := add 20 n
   let contested := filedBy due x.petitionToQuash && filedBy due x.bothCopiesByRequiredMail
   let tooSoon := d.stamp ≤ (add 23 n).stamp
   { common with noticeTimelyHere := some ok, nominalLastToSeekQuash := some due,
                 completedContestInTime := contested,
                 earlyOrPetitionBarToExamination := some (tooSoon || (contested && !x.judicialPermissionOrComplainantConsent)) }
theorem timing_independent (x : RequiredRecords) (n : Date)
    (h : needThird x) (k : x.noticeWithCopyRightsAndProperMethod=some n)
    (m : x.daySetAndTestedForRecords = add 23 n) (j : n.stamp ≤ (add 3 x.delivered).stamp) :
    (summoned x).noticeTimelyHere = some true ∧
    (summoned x).earlyOrPetitionBarToExamination = some true := by
  simp [summoned,h,k,m,j]
def noticeToSubject : Article "US:7609" := ⟨onFacts summoned⟩
def serviceMethod : Article "US:7603" := ⟨onFacts properService⟩
def reasonableAppearance : Article "US:7605" := ⟨onFacts appearance⟩
def enforce (x : RequiredRecords) : Except String SummonsResult := do
  let dates := [x.noticeWithCopyRightsAndProperMethod,x.petitionToQuash,x.bothCopiesByRequiredMail]
  if !x.exceptionScopeOrdinarySummonsAndCalendarChecked || !x.summons.valid2025 ||
     !x.delivered.valid || !x.daySetAndTestedForRecords.valid ||
     (x.thirdPartyRecordKeeper && x.noticeException==some .criminalInvestigatorNonRecordkeeper) ||
     x.delivered.stamp<x.summons.stamp || x.daySetAndTestedForRecords.stamp<x.delivered.stamp ||
     (dates.any (fun q => q.any (fun d => !d.valid || d.stamp < x.delivered.stamp))) ||
     (x.petitionToQuash.any (fun d => !filedBy d x.noticeWithCopyRightsAndProperMethod)) ||
     (x.bothCopiesByRequiredMail.any (fun d => !filedBy d x.petitionToQuash)) then
      throw "Ordinary 2025 records summons only. Verify event order, scope, unextended dates and formal service."
  return summoned x
def hearingAt (afterNotice : Nat) (copyDay : Option Nat := none) : RequiredRecords :=
 let n : Date := ⟨2025,4,1⟩
 ⟨⟨2025,3,26⟩,⟨2025,3,31⟩,false,true,true,false,true,false,false,true,none,some n,add afterNotice n,
   copyDay.map (fun _ => add 20 n),copyDay.map (fun day => add day n),false,true⟩
end TaxLaw.Examination
