import TaxLaw.ReviewProcedureCommon
import TaxLaw.FranchiseLienRelease
import TaxLaw.FranchiseCollectionReview

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)
open California.Statute (plusDays)

structure LienMail where
  procedure : LienProcedure
  recordedOnRealProperty : Bool
  noticeOfRecordingToDebtor : Bool
  previousMailToAddressOfRecordReturned : Bool
  forwardingAddress : Bool
  deriving Repr, ToJson, FromJson

def civilMailException (q : LienMail) :=
  q.recordedOnRealProperty && q.previousMailToAddressOfRecordReturned && !q.forwardingAddress
def postFilingMail (q : LienMail) :=
  q.noticeOfRecordingToDebtor && (fifthDay q.procedure).any (fun fifth =>
    q.procedure.record.writtenNoticeMailed.any (fun d => d.valid && fifth.stamp ≤ d.stamp))

def recordedNotice (q : LienMail) : Findings :=
  let x := q.procedure
  let r := x.record
  let active := processDates r && x.person19221 && x.recordedUnder7150Or7220
  let fifth := fifthDay x
  let fifthDate := fifth.getD r.firstLevyOrLienRecorded
  let hasDate := active && fifth.isSome
  let requested := r.requested.any (lienReviewWindow fifthDate)
  [showIf (active && fifth.isNone) (.missing "Valid lien filing date and holidays."),
   showIf hasDate (.date fifthDate),
   showIf (active && civilMailException q) (.reference "Civil Code §2885 returned-mail exception. RTC §19225(a)(1) independently requires written notification."),
   showIf (active && !civilMailException q && !postFilingMail q)
     (.duty "Mail the debtor notice of the recording no less than five business days after filing."),
   showIf (active && !requiredContents r lienItems)
     (.duty "Explain the unpaid tax, review window, independent review and release procedure in simple terms."),
   showIf (active && q.recordedOnRealProperty) (.finding "Civil Code §2885 preserves constructive notice, force, effect and priority despite notification failure" true),
   showIf hasDate (.date (plusDays 1 fifthDate)), showIf hasDate (.date (plusDays 15 fifthDate)),
   showIf (hasDate && requested && !r.earlierReviewUnderThisSectionForSamePeriod)
     (.right "One independent review for this period, subject to §21015.5(c).")]

def earlyLienMail : LienMail := ⟨⟨initialLevy.record,true,true,true,[],true⟩,true,true,false,false⟩
def filedLienMail : LienMail :=
  let r := {initialLevy.record with writtenNoticeMailed := some ⟨2025,4,8⟩, requested := some ⟨2025,4,23⟩}
  {earlyLienMail with procedure := {earlyLienMail.procedure with record := r}}
def lienMailRule := ReviewEvidence.rule recordedNotice filedLienMail

set_option maxRecDepth 15000 in
theorem lien_filing_precedes_mailing :
    postFilingMail earlyLienMail = false ∧ postFilingMail filedLienMail = true ∧
    fifthDay filedLienMail.procedure = some ⟨2025,4,8⟩ ∧
    lienReviewWindow ⟨2025,4,8⟩ ⟨2025,4,23⟩ = true ∧
    lienReviewWindow ⟨2025,4,8⟩ ⟨2025,4,24⟩ = false ∧
    civilMailException {earlyLienMail with previousMailToAddressOfRecordReturned := true} = true :=
  by decide +kernel

structure FilingOrder where
  lien : RecordedLien
  sameDayProofBeforeRecording : Option Bool
  deriving Repr, ToJson, FromJson

def proofFirst (q : FilingOrder) :=
  let l := q.lien
  if demonstratedError l && l.alreadyFiled &&
      l.establishedErrorWithSubstantialEvidence == some l.proposedOrActualFiling
  then q.sameDayProofBeforeRecording
  else some (evidenceBeforeFiling l)

def lienRemedies (x : FilingOrder) : Findings :=
  let l := x.lien
  let active := activeLien l
  let first := proofFirst x
  let barred := active && (!mailClear l || first == some true)
  let filed := active && l.alreadyFiled
  let mandatory := requiresCorrection l
  let byDay := releaseMailBy l
  [showIf (active && first.isNone) (.missing "Sequence of recording and proof on the same date."),
   showIf (barred && !filed) (.barred "Recording or filing this lien"),
   showIf (filed && (barred || demonstratedError l) && !mandatory)
     (.reference "RTC §21019(c),(d). Determine whether the filing was in error or contrary to procedure."),
   showIf mandatory (.duty "Promptly mail an error release to the taxpayer and recording entity."),
   showIf (mandatory && byDay.isSome) (.date (byDay.getD l.proposedOrActualFiling)),
   showIf (mandatory && byDay.isNone) (.missing "Error determination, receipt of recording information and working-day calendar."),
   showIf (mandatory && l.blocksLawfulTransaction) (.duty "Issue the release immediately to the appropriate party."),
   showIf (mandatory && l.copiesRequested) (.duty "Mail a copy to major credit reporting companies in the filing county."),
   showIf (filed && l.facilitatesOrBenefitsBoth) (.reference "RTC §21019(e),(f) independent grounds and expedited release.")]

def filingRule := ReviewEvidence.rule lienRemedies ⟨lienError,none⟩

set_option maxRecDepth 16000 in
theorem proof_order_and_agreement :
    proofFirst ⟨lienError,none⟩ = some false ∧
    releaseMailBy lienError = some ⟨2025,2,14⟩ ∧
    releaseMailBy {lienError with agreementPermitsLien := true} = none ∧
    proofFirst ⟨{lienError with proposedOrActualFiling := ⟨2025,2,2⟩},none⟩ = none ∧
    proofFirst ⟨{lienError with proposedOrActualFiling := ⟨2025,2,2⟩},some true⟩ = some true :=
  by decide +kernel
end TaxLaw.ReviewProcedure
