import TaxLaw.HearingEvidence
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
structure OfficeTime where
  assessmentOrBoardAct : Bool
  auditorOrCollectorAct : Bool
  grantedByController : Bool
  grantedByBoardOrDirector : Bool
  publicCalamity : Bool
  days : Nat
def permittedDays (q : OfficeTime) : Bool := q.days ≤ (if q.publicCalamity then 40 else 30)
def extendBoard : Article "CA:155" :=
  ⟨direct (fun q : OfficeTime => q.assessmentOrBoardAct && q.grantedByBoardOrDirector && permittedDays q)
    (fun q => (q.days,"Same extension for dependent Board act. Director notifies auditor, collector and grantee in writing. Report own actions to Board next regular meeting."))⟩
def extendController : Article "CA:155.3" :=
  ⟨direct (fun q : OfficeTime => q.auditorOrCollectorAct && q.grantedByController && permittedDays q)
    (fun q => (q.days,"Same for dependent Controller act. Controller notifies auditor, collector, assessor and supervisors in writing."))⟩
structure ShortName where
  townshipRangeSectionOrPart : Bool
  approved : Bool
  eachPageExplainedOrRefersToThisVolumeList : Bool
  adopted109_6AndPublicListAtCollector : Bool
def abbreviation : Article "CA:156" :=
  ⟨direct (fun z : ShortName => z.townshipRangeSectionOrPart || (z.approved &&
    (z.eachPageExplainedOrRefersToThisVolumeList || z.adopted109_6AndPublicListAtCollector)))
    (fun _ => "May abbreviate for real property assessment, advertisement and tax sale. Assessor furnishes list to collector.")⟩
def regulationSales : Article "CA:158" :=
  ⟨direct (fun taxSaleDeedOrRedemptionProcedure : Bool => taxSaleDeedOrRedemptionProcedure)
    (fun _ => "Controller supervises and may issue rules binding all county officials")⟩
def situsService : Article "CA:160" :=
  ⟨direct (fun countyActionSitus : Bool × String => countyActionSitus.1)
    (fun s => ("Serve quiet title process on county tax collector",s.2))⟩
inductive OfficialCopy where
  | redemptionCertificate | installmentRedemption | assessedEntry | photograph (cents : Nat)
def copies : Article "CA:162" := ⟨direct (fun notBarred : Bool × OfficialCopy => notBarred.1)
    (fun s => ((match s.2 with | .photograph n => n+100 | _ => 100),"County general fund"))⟩
def paidCertificate : Article "CA:162.1" :=
  ⟨direct (fun lawfulBoardFeeAndActualReasonableCost : Bool × Nat => lawfulBoardFeeAndActualReasonableCost.1)
     (fun s => s.2)⟩
def recorderProcess : Article "CA:162.5" :=
  ⟨direct (fun noncountyLawCountyFeeNonstate : Bool × Bool × Bool =>
    noncountyLawCountyFeeNonstate.1 && noncountyLawCountyFeeNonstate.2.1)
    (fun s => ("Recorder follows agency enactment with county process and effect",s.2.2))⟩
def lienReports : Article "CA:163" :=
  ⟨direct (fun receivesUnder1911Or1913Or1915 : Bool × Bool => receivesUnder1911Or1913Or1915.1)
    (fun s => ("Report original lien and principal balance for each parcel annually to assessor",
     if s.2 then some "Paid off. Include payment date, amount and party." else none))⟩
def titleService : Article "CA:163.5" :=
  ⟨direct (fun quietTitleOrVoidTaxDeedOfAnyAgency : Bool => quietTitleOrVoidTaxDeedOfAnyAgency)
    (fun _ => "Apply comparable provisions as nearly as possible. County or State means agency, Controller its governing body, district attorney its counsel.")⟩
inductive TaxOffice where
  | state | county | city | irrigation | other
  deriving DecidableEq
def accounting : TaxOffice → String
  | .city | .county => "Auditor"
  | .irrigation => "Secretary of directors"
  | _ => "As designated by governing body"
def collectionsAudit : Article "CA:164" :=
  ⟨direct (fun x : TaxOffice × TaxOffice × Bool => x.1 != .state && x.2.1 != .state && x.2.2)
    (fun x => (accounting x.1,"May audit other's shared collections. Bodies may agree to accept one report."))⟩
def swornCopy : Article "CA:168" :=
  ⟨direct (fun filedAndCertifiedCollector : Bool × Bool => filedAndCertifiedCollector.1 && filedAndCertifiedCollector.2)
    (fun _ => "Filed manual signature with Secretary of State and certified under oath. Facsimile may replace with equal legal effect.")⟩
structure BOEForm where
  assessorElectronic441 : Bool
  civil1633Signature : Bool
  perjuryBlockCoversAll : Bool
  authenticationApproved : Bool
  reasonableAcceptanceCost : Nat
def digitalSign : Article "CA:168.1" :=
  ⟨direct (fun x : BOEForm => x.assessorElectronic441 && x.civil1633Signature &&
    x.perjuryBlockCoversAll && x.authenticationApproved)
    (fun x => ("Must accept, equal legal effect. County to adopt procedures. Optional cost fee.",x.reasonableAcceptanceCost))⟩
def otherOfficer : Article "CA:168.5" :=
  ⟨direct (fun clerkRequiredFreeAnd1181 : Bool × Bool => clerkRequiredFreeAnd1181.1 && clerkRequiredFreeAnd1181.2)
    (fun _ => "Substitute notary or county official may acknowledge without charge")⟩
def uniformity : Article "CA:169" := ⟨onFacts (fun _ : Unit => "Board to encourage uniform appraisal and assessment statewide")⟩
end TaxLaw.Parcel
