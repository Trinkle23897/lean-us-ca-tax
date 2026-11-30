import TaxLaw.ExemptionComponents
import TaxLaw.ExemptionEvidence

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ParcelClaims
open California (Date)

structure ContinuingClaim where
  evidence : List Field
  writtenSchoolAgreement : Bool
  priorGranted : Bool
  lien : Date
  titleChanged : Bool
  useEnded : Bool
  cardReturned : Bool
  signedWithTitle : Bool
  wrongGrantIndicated : Bool
  ineligiblePartValue : Nat
  escapeAuthorized : Bool
  failedRequiredNotice : Bool
  taxOnEscapedValueCents : Nat
  deriving Repr, ToJson, FromJson
namespace ContinuingClaim
def ready (c : ContinuingClaim) (kind : Affidavit) :=
  (missing kind c.writtenSchoolAgreement c.evidence).isEmpty
def field (c : ContinuingClaim) (f : Field) := metTest (c.evidence.contains f)
def churchRows (c : ContinuingClaim) : List EstimateLine :=
  [metTest (c.ready .church),c.field .solelyWorshipBuildingAndEquipment,c.field .landNecessary,
   taxUnless c.priorGranted c.titleChanged "Mail prior recipient the annual church claim form before lien date."]
def cemeteryRows (c : ContinuingClaim) : List EstimateLine :=
  [metTest (c.ready .cemetery),c.field .burialOrCareOnly,c.field .notForProfit]
def noReply (c : ContinuingClaim) (prior : Bool) :=
  taxLine (prior && !c.cardReturned) "Assessor may inspect onsite. Nonreturn alone preserves the exemption."
def cemeteryNoticeRows (c : ContinuingClaim) : List EstimateLine :=
  let due := c.priorGranted
  [taxLine due "Mail notice before lien date.",taxLine due "Use Board form.",
   taxLine due "Specify disqualification circumstances.",
   taxLine due "Specify duty to report loss of qualification.",
   taxLine due "Include optional return card.",metTest due,
   taxLine due "Ask whether burial, permanent deposit or care use will continue.",
   taxLine (due && c.cardReturned) (if c.useEnded then "No." else "Yes."),
   metTest (due && c.cardReturned && c.signedWithTitle),c.noReply due]
def continued (c : ContinuingClaim) := c.priorGranted && !c.titleChanged && !c.useEnded
def cancel (c : ContinuingClaim) := c.wrongGrantIndicated && c.ineligiblePartValue > 0
def escape (c : ContinuingClaim) := c.ineligiblePartValue > 0 && c.escapeAuthorized
-- For a proportional ad valorem levy, tax on 10% of the assessment
-- is 10% of tax on the escaped value. Keep tenths of a cent through the cap.
def penaltyTenths (c : ContinuingClaim) :=
  if c.escape && c.failedRequiredNotice then min c.taxOnEscapedValueCents 250000 else 0
def religiousRows (c : ContinuingClaim) : List EstimateLine :=
  [taxLine true "Submit exemption affidavit to assessor.",metTest (c.ready .religious),
   c.field .solelyReligious,c.field .landNecessary,c.field .exclusivelyReligiousOwner,
   c.field .notForProfit,c.field .noInurement,
   taxLine c.continued "Prior religious exemption continues." ++
     taxLine (c.priorGranted && (!c.continued || c.ineligiblePartValue>0))
       "Notify assessor of ineligibility by February 15.",
   taxLine c.wrongGrantIndicated "Reassess eligibility." ++
     taxLine c.cancel "Cancel ineligible portion immediately." ++ baseLine c.cancel c.ineligiblePartValue,
   baseLine c.escape c.ineligiblePartValue ++ taxLine c.escape "Escape assessment with §506 interest." ++
     fractionLine (c.escape && c.failedRequiredNotice) c.penaltyTenths 1000]
def religionNotice (c : ContinuingClaim) : List EstimateLine :=
  let due := c.lien.year ≥ 1983 && c.priorGranted
  [taxLine due "Mail previous religious recipients before lien date.",
   taxLine due "Use Board form with loss of eligibility circumstances and duty to inform assessor.",
   taxLine due "Include card for return by those seeking continued eligibility.",
   taxLine due "Ask continuing use, signature and title." ++ c.noReply due]
def collegeRows (c : ContinuingClaim) : List EstimateLine :=
  [metTest (c.ready .college),metTest (c.evidence.contains .collegiate && c.evidence.contains .notForProfit),
   c.field .institutionalGrounds,c.field .solelyEducational,
   taxLine true "Assessor may require further proof.",
   taxLine true "Grounds may consist of separate tracts."]
def schoolRows (c : ContinuingClaim) : List EstimateLine :=
  [metTest (c.ready .publicSchool),c.field .ownerAndSchoolAndExclusiveUse,
   metTest (c.evidence.contains .agreementTerms && (!c.writtenSchoolAgreement || c.evidence.contains .copy))]
end ContinuingClaim

structure AbandonedCemetery where
  unincorporated : Bool
  unknownAuthority : Bool
  residentsUsedBefore1900 : Bool
  noNewBurials : Bool
  deriving Repr, ToJson, FromJson
def AbandonedCemetery.rows (q : AbandonedCemetery) : List EstimateLine :=
  let skip := noCemeteryForm (q.unincorporated,q.unknownAuthority,q.residentsUsedBefore1900,q.noNewBurials)
  [taxLine skip "Dispense with cemetery affidavit under the special rule.",
   metTest q.residentsUsedBefore1900, metTest q.noNewBurials,
   taxLine skip "Cancel erroneously imposed tax, penalty and interest under §4985 et seq."]

def convertedMeetingHouse (liabilityCents : Nat) : ContinuingClaim :=
  ⟨required false .religious,false,true,⟨2025,1,1⟩,false,true,false,false,
    true,300000,true,true,liabilityCents⟩
def municipalSchool : ContinuingClaim :=
  {convertedMeetingHouse 0 with writtenSchoolAgreement:=true,evidence:=required false .publicSchool}
def pioneerBurial : AbandonedCemetery := ⟨true,true,true,true⟩
theorem accrued_religious_penalty_limit (q : ContinuingClaim) : q.penaltyTenths ≤ 250000 := by
  unfold ContinuingClaim.penaltyTenths
  split <;> omega
theorem school_written_copy :
    municipalSchool.ready .publicSchool=false ∧
    ({municipalSchool with writtenSchoolAgreement:=false}).ready .publicSchool=true := by decide

end TaxLaw.IncomeDeductionsLaw
