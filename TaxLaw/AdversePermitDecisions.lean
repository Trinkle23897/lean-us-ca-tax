import TaxLaw.SeparateSellerPermits
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Permits
open California (Date)

/-- Both dates are actual dates. The first presupposes effective
    service of a qualifying written show-cause notice. -/
def mayRevoke (p : Hearing) :=
   if p.prescribedWrittenShowCauseNoticeServed.valid && p.hearingHeld.valid then
     some (eligibleRevoke p) else none

theorem hearing_before_discretion (x : Hearing) (v : Bool) :
   mayRevoke x = some v ↔ x.prescribedWrittenShowCauseNoticeServed.valid ∧ x.hearingHeld.valid ∧
     (v ↔ x.violation ∧
      (California.Statute.plusDays 10 x.prescribedWrittenShowCauseNoticeServed).stamp≤x.hearingHeld.stamp) := by
   simp [mayRevoke,eligibleRevoke];grind

structure PermitDenial where
    applicant : Respond
    noticeDated : Date
    asOf : Date
    deriving Repr,ToJson,FromJson

def windowOpens (s : PermitDenial) :=
    s.applicant.writtenDenialEffectivelyServed.any (fun day =>
       day.valid && s.noticeDated.valid && s.noticeDated.stamp≤day.stamp && day.stamp≤s.asOf.stamp)

def appealDue (s : PermitDenial) := (California.Statute.plusDays 30 s.noticeDated).stamp

def timelyAppeal (s : PermitDenial) :=
    s.applicant.requestedInWriting.any (fun d =>
       d.valid && s.noticeDated.stamp≤d.stamp && d.stamp≤s.asOf.stamp && d.stamp≤appealDue s)

structure Refusal where
   mayRefuseForFinalDebt : Bool
   maySeekRevocationAfterOwnDefault : Bool
   mustConsiderCompromise : Bool
   noticeRequiredOnDenial : Bool
   reconsiderationDueStamp : Option Nat
   hearingByRight : Bool
   finalAfterPeriod : Bool
   deriving Repr,ToJson,DecidableEq

/-- Service and date on the denial notice can differ. Subdivision
    (e)(2) measures the request period from the date of the notice.
    'asOf' denotes the start of a civil day. -/
def refusalAt (s : PermitDenial) : Refusal :=
   let hearing := timelyAppeal s
   let issued := windowOpens s
   ⟨refuse s.applicant,s.applicant.ownInstallmentDefaultAfterIssuance,true,true,
    if issued then some (appealDue s) else none,
    issued && hearing,issued && !hearing && s.asOf.stamp>appealDue s⟩

theorem final_debt_plan_and_controllers (s : Respond) :
    refuse s ↔ (s.own.outstandingFinalUnderThisPart ∧ ¬s.own.currentOn6832Plan) ∨
        (¬s.individual ∧ ∃ p∈s.controllers22971,p.outstandingFinalUnderThisPart ∧ ¬p.currentOn6832Plan) := by
    simp [refuse,outstanding,List.any_eq_true]

def decideRefusal (s : PermitDenial) :=
    if s.asOf.valid && (s.applicant.writtenDenialEffectivelyServed.isNone || windowOpens s) &&
       s.applicant.requestedInWriting.all (fun day => day.valid &&
          day.stamp≥s.noticeDated.stamp && windowOpens s)
    then some (refusalAt s) else none

theorem hearing_or_finality (s : PermitDenial) (v : Refusal) :
    decideRefusal s=some v ↔ s.asOf.valid ∧
     (s.applicant.writtenDenialEffectivelyServed.isNone ∨ windowOpens s) ∧
     s.applicant.requestedInWriting.all (fun day => day.valid && day.stamp≥s.noticeDated.stamp && windowOpens s) ∧
     v.mayRefuseForFinalDebt=refuse s.applicant ∧
     v.maySeekRevocationAfterOwnDefault=s.applicant.ownInstallmentDefaultAfterIssuance ∧
     v.mustConsiderCompromise ∧ v.noticeRequiredOnDenial ∧
     v.reconsiderationDueStamp=(if windowOpens s then some (appealDue s) else none) ∧
     (v.hearingByRight ↔ windowOpens s ∧ timelyAppeal s) ∧
     (v.finalAfterPeriod ↔ windowOpens s ∧ ¬timelyAppeal s ∧ appealDue s<s.asOf.stamp) := by
    cases v; simp [decideRefusal,refusalAt]; grind

def denial (day : Nat) : PermitDenial :=
   ⟨⟨⟨true,true⟩,false,[⟨true,false⟩],false,some ⟨2025,3,5⟩,some ⟨2025,4,day⟩⟩,
    ⟨2025,3,3⟩,⟨2025,4,6⟩⟩
end TaxLaw.RetailTransactionsLaw
