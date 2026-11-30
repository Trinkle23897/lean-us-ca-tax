import TaxLaw.CaliforniaExemptEquipment
import TaxLaw.ExemptionEvidence
import TaxLaw.HomeClaimWindows

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)

structure ExemptTitle where
  shownRecordedAtLien : Bool
  veteran : Bool
  unrecordedContractProduced : Bool
  purchaseAffidavit : Bool
  affidavitOfTaxObligation : Bool
  welfareSubstitutePermitted : Bool
  substituteCurrent : Bool
  deriving Repr, ToJson, FromJson

namespace ExemptTitle
def proved (q : ExemptTitle) :=
  ParcelClaims.recorded (q.veteran,q.shownRecordedAtLien,q.unrecordedContractProduced,
    q.purchaseAffidavit && q.affidavitOfTaxObligation,q.welfareSubstitutePermitted,q.substituteCurrent)
def rows (q : ExemptTitle) : List EstimateLine :=
  [metTest q.proved ++ taxLine (!q.proved) "Waiver for failure to establish timely recordation or substitute.",
   metTest (q.veteran && q.unrecordedContractProduced),metTest q.purchaseAffidavit,metTest q.affidavitOfTaxObligation,
   metTest (!q.veteran && q.welfareSubstitutePermitted && q.substituteCurrent)]
end ExemptTitle

open ExemptTitle in
theorem veteran_needs_tax_obligation (q : ExemptTitle) (v : q.veteran=true)
    (missing : q.shownRecordedAtLien=false) (h : q.affidavitOfTaxObligation=false) : q.proved=false := by
  simp [proved,ParcelClaims.recorded,v,missing,h]

structure CharityClearance where
  welfareInsteadOfVeteransOrganization : Bool
  requested : Bool
  firstTime : Bool
  identifyingParticulars : Bool
  certifiedFinancials : Bool
  articlesAndAmendments : Bool
  validAgencyLetter : Bool
  other214Or215_1Requirements : Bool
  excessiveCompensation : Bool
  privateBenefit : Bool
  originallyIssued : Bool
  laterFoundIneligible : Bool
  writtenAppealWithSpecificGrounds : Bool
  daysAfterNoticeMailed : Option Nat
  writtenWaiverOfHearing : Bool
  deriving Repr, ToJson, FromJson

namespace CharityClearance
def documents (q : CharityClearance) :=
  !q.firstTime || (q.identifyingParticulars && q.certifiedFinancials && q.articlesAndAmendments && q.validAgencyLetter)
-- §215.1(b) incorporates §214(a)(2),(4) for veterans' organizations.
-- The inputs here record findings under those provisions. A previously issued certificate remains valid until the
-- staff acts under §254.6(e), independently of present entitlement.
def meets (q : CharityClearance) :=
  q.other214Or215_1Requirements && !(q.excessiveCompensation || q.privateBenefit)
def issue (q : CharityClearance) := q.requested && q.documents && q.meets
def current (q : CharityClearance) := ParcelClaims.clearance q.originallyIssued q.laterFoundIneligible
def timelyAppeal (q : CharityClearance) :=
  q.writtenAppealWithSpecificGrounds && q.daysAfterNoticeMailed.any (fun d => d ≤ 60)
def appealRow (q : CharityClearance) (negative : Bool) :=
  metTest (negative && q.timelyAppeal) ++
  missingEstimate (negative && q.writtenAppealWithSpecificGrounds && q.daysAfterNoticeMailed.isNone)
    "Check filing within 60 days after mailing."
def rows (q : CharityClearance) : List EstimateLine :=
  let reject := q.requested && !q.meets
  let revoke := q.originallyIssued && q.laterFoundIneligible
  let hearing := fun negative=>taxLine (negative && q.timelyAppeal)
    (if q.writtenWaiverOfHearing then "Decide without hearing by written agreement. Give written reasons."
      else "BOE hearing, written findings or decision.")
  let t := metTest
  [t q.requested,t q.issue,t q.excessiveCompensation,t q.privateBenefit,t q.documents,t q.certifiedFinancials,
   t q.articlesAndAmendments,t q.validAgencyLetter,taxLine reject "Notify organization of ineligibility.",
   q.appealRow reject,hearing reject,t q.current,
   taxLine revoke "Revoke and notify claimant and each county assessor.",
   q.appealRow revoke,hearing revoke,taxLine true "Board may audit §214 eligibility.",taxLine true "State Board of Equalization."]
end CharityClearance

structure PropertyClearance where
  certificate : CharityClearance
  filedCertificateWithAssessor : Bool
  titleRequired : Bool
  title : ExemptTitle
  year : Nat
  previousAward214_15Or231 : Bool
  unchangedOwnership : Bool
  exclusivePublicOr214_15Use : Bool
  claimFiled : Option Date
  filedByFive : Bool := true
  verifiedAdjustedDeadline : Option Date := none
  rejectionNotice255c : Option Date := none
  financialsRequestedInWriting : Bool := false
  furnished : Bool := false
  expansionJustified : Bool := true
  actualExemptUseNecessaryExtent : Bool := true
  eligibleAtLien : Bool := true
  deniedByAssessor : Bool := false
  refundDenied : Bool := false
  errorIndicated : Bool := false
  mistakenAward : Nat := 0
  failedRequiredNotice : Bool := false
  interest506Cents : Nat := 0
  deriving Repr, ToJson, FromJson

namespace PropertyClearance
def continuous (q : PropertyClearance) :=
  q.certificate.welfareInsteadOfVeteransOrganization && q.previousAward214_15Or231 &&
    q.unchangedOwnership && q.exclusivePublicOr214_15Use
def deadline (q : PropertyClearance) : Date :=
  q.verifiedAdjustedDeadline.getD ⟨q.year,2,15⟩
def onTime (q : PropertyClearance) :=
  q.continuous || q.claimFiled.any (fun d =>
    let lien : Date := ⟨q.year,1,1⟩
    let usual := q.deadline.valid && PositionOnRoll.inWindow d lien q.deadline &&
      (d.stamp < q.deadline.stamp || q.filedByFive)
    let alternative := q.certificate.welfareInsteadOfVeteransOrganization && q.rejectionNotice255c.any
      (fun n => n.valid && n.stamp ≥ lien.stamp && PositionOnRoll.inWindow d n (California.Statute.plusDays 15 n))
    d.valid && (usual || alternative))
def eligible (q : PropertyClearance) :=
  q.certificate.current && q.certificate.meets && q.eligibleAtLien && q.expansionJustified && q.actualExemptUseNecessaryExtent &&
  (q.certificate.welfareInsteadOfVeteransOrganization || q.filedCertificateWithAssessor) &&
  (!q.titleRequired || q.title.proved) && (!q.financialsRequestedInWriting || q.furnished)
def notificationDue (q : PropertyClearance) :=
  q.certificate.welfareInsteadOfVeteransOrganization && q.previousAward214_15Or231 &&
    (!q.unchangedOwnership || !q.exclusivePublicOr214_15Use || !q.eligibleAtLien || !q.certificate.current || !q.certificate.meets)
def fullClaim (q : PropertyClearance) := q.eligible && q.onTime && !q.deniedByAssessor
def penaltyCents (q : PropertyClearance) := if q.failedRequiredNotice then min (10*q.mistakenAward) 25000 else 0
def rows (q : PropertyClearance) : List EstimateLine :=
  let t := metTest
  let award := q.previousAward214_15Or231
  let denied := q.deniedByAssessor
  let escaped := q.mistakenAward>0
  [quarterDate (!q.continuous) q.deadline ++ t q.fullClaim,
   t q.certificate.current ++ t q.financialsRequestedInWriting,t q.eligible,t q.expansionJustified,
   t q.actualExemptUseNecessaryExtent,taxLine true "Assessor may verify §214 compliance.",t denied,taxLine denied "Send written denial and remedies.",
   t denied,taxLine denied "Claim refund with county.",taxLine q.refundDenied "Seek refund in superior court.",
   t q.continuous ++ quarterDate q.notificationDue q.deadline,taxLine award "Mail annual notice before the lien date.",
   taxLine award "Supply prescribed notice and return information.",
   taxLine award "Reaffirm. Failure alone permits inquiry without waiver.",
   taxLine (q.errorIndicated || escaped) "Redetermine eligibility." ++
     baseLine escaped q.mistakenAward ++ taxLine escaped "Cancel ineligible portion immediately.",
   baseLine escaped q.mistakenAward ++ installmentLine escaped q.interest506Cents ++
     installmentLine (escaped && q.failedRequiredNotice) q.penaltyCents,
   taxLine true "Board reviews administration during its assessment roll survey.",taxLine true "State Board of Equalization."]
end PropertyClearance

def waterTitle : ExemptTitle := ⟨false,false,false,false,false,true,true⟩
def renewedProperty (change : Bool) : PropertyClearance :=
  { certificate:=⟨true,true,false,true,true,true,true,true,false,false,true,false,false,none,false⟩,
    filedCertificateWithAssessor:=true,titleRequired:=true,title:=waterTitle,year:=2025,previousAward214_15Or231:=true,
    unchangedOwnership:=!change,exclusivePublicOr214_15Use:=true,claimFiled:=none }

def certificateAppeal (days : Nat) : CharityClearance :=
  { (renewedProperty false).certificate with
    laterFoundIneligible:=true, writtenAppealWithSpecificGrounds:=true, daysAfterNoticeMailed:=some days }

def onFebruaryDeadline (byFive : Bool) : PropertyClearance :=
  {renewedProperty true with claimFiled:=some ⟨2025,2,18⟩, verifiedAdjustedDeadline:=some ⟨2025,2,18⟩, filedByFive:=byFive}

theorem affidavit_on_due_date :
    (onFebruaryDeadline true).onTime=true ∧ (onFebruaryDeadline false).onTime=false ∧
    ({renewedProperty true with claimFiled:=some ⟨2024,2,15⟩} : PropertyClearance).onTime=false := by decide

theorem appeal_after_mailing :
    (certificateAppeal 60).timelyAppeal=true ∧ (certificateAppeal 61).timelyAppeal=false ∧
    ({renewedProperty false with exclusivePublicOr214_15Use:=false} : PropertyClearance).notificationDue=true :=
  by decide

theorem benefit_bars_clearance (q : CharityClearance) (d : q.privateBenefit=true) : q.issue=false := by
  simp [CharityClearance.issue,CharityClearance.meets,d]

theorem organization_and_parcel_separate :
    (renewedProperty false).fullClaim=true ∧ (renewedProperty true).fullClaim=false ∧
    ({renewedProperty false with deniedByAssessor:=true} : PropertyClearance).fullClaim=false ∧
    ({renewedProperty true with failedRequiredNotice:=true,mistakenAward:=3000} : PropertyClearance).penaltyCents=25000 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
