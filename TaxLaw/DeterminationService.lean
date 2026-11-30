import TaxLaw.ShopNotice
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants
inductive NoticePurpose where
  | deficiency | missingEstimate | jeopardy | redetermination
  deriving Repr, ToJson, FromJson, DecidableEq

def governingService : NoticePurpose → String
  | .deficiency => "6486"
  | .missingEstimate => "6515"
  | .jeopardy => "6539"
  | .redetermination => "6566"

structure Delivery where
  purpose : NoticePurpose
  writtenToProperRecipient : Bool
  method : Service
  promptEstimateDeterminationAndPenalty : Bool
  deriving Repr, ToJson, FromJson

def delivered (x : Delivery) := x.writtenToProperRecipient &&
   (x.purpose  !=  .missingEstimate || x.promptEstimateDeterminationAndPenalty)

inductive NoticeDay where
  | wrongProcedure | unmetRequirements | validOn (day : Date)
  deriving Repr, ToJson, DecidableEq

def serviceLaw (k : String) (x : Delivery) : Option (Resolution NoticeDay) :=
  let d := served x.method
  if d.any (fun day => !day.valid) then none
  else some ⟨governingService x.purpose == k,!delivered x,.wrongProcedure,
          (d.map NoticeDay.validOn).getD .unmetRequirements,.unmetRequirements⟩

theorem procedure_deadline_start (k : String) (x : Delivery) (day : Date) :
    resolve (serviceLaw k) x=some (.validOn day) ↔
        governingService x.purpose=k ∧ delivered x ∧ served x.method=some day ∧ day.valid := by
  cases h : served x.method <;> simp [resolve,serviceLaw,Resolution.result,h] <;> grind

def officialDay (x : Delivery) : Option Date :=
  match resolve (serviceLaw (governingService x.purpose)) x with
  | some (.validOn d) => some d
  | _ => none

theorem officialDay_iff (x : Delivery) (d : Date) :
    officialDay x=some d ↔ delivered x ∧ served x.method=some d ∧ d.valid := by
  have h := procedure_deadline_start (governingService x.purpose) x d
  simp only [true_and] at h
  unfold officialDay
  split <;> grind

def julyService (p : NoticePurpose) (lostMail : Bool) : Delivery :=
  ⟨p,true,.securePortal false lostMail true ⟨2025,7,1⟩,true⟩

theorem electronic_notice_iff (d : Date) (valid : d.valid) (asked missing email : Bool) :
    officialDay ⟨.deficiency,true,.securePortal asked missing email d,false⟩ = some d ↔
      asked ∨ missing ∧ email := by
  simp [officialDay_iff,delivered,served,valid];grind

theorem required_service (k : String) (x : Delivery) (v : NoticeDay) :
    resolve (serviceLaw k) x=some v ↔ permits (serviceLaw k) x v :=
  prescribed_effect (serviceLaw k) x v
end TaxLaw.ReturnsAndCollectionLaw
