import TaxLaw.OrdinaryRedetermination
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open California.Statute (plusDays)
structure ResolutionPlan where
  taxDueOn : Date
  writtenAgreementOn : Option Date
  mutualConsentToModify : Bool
  performsInFull : Bool
  fraud : Bool
  collectionInJeopardy : Bool
  mailedTermination : Option Date
  explainedBasisAndRightToReview : Bool
  penalty6565 : Nat
  deriving Repr, ToJson, FromJson

def termination (q : ResolutionPlan) : Option Date :=
  if q.performsInFull || q.collectionInJeopardy || !q.explainedBasisAndRightToReview
  then none else q.mailedTermination.map (plusDays 15)

def within45 (q : ResolutionPlan) :=
  onTime q.taxDueOn (plusDays 45 q.taxDueOn) q.writtenAgreementOn

def waiveCollectionPenalty (q : ResolutionPlan) := !q.fraud && q.performsInFull && within45 q

inductive AgreementEvent where
 | terms (q : ResolutionPlan)
 | ledger (inForce : Bool) (initial accrued : Nat) (payments : List Nat)
 | offer (under6291 under6405 outgoingReturnOrDeterminationOrDecision : Bool)
 deriving Repr, FromJson, ToJson

inductive PlanEffect where
  | noDutyHere | boardMayAgreeInWriting
  | agreement (mayModify : Bool) (waived6565 remaining6565 : Nat) (balanceDueAfterNotice : Option Date)
     (reviewOfTerminationWithoutStay : Bool)
  | statement (initial paid : Nat) (closing : Int)
  | mailPlainLanguageNoticeAtSameTime
  deriving Repr, DecidableEq, ToJson

def installmentAgreement (q : ResolutionPlan) : Option (Resolution PlanEffect) := do
  guard (q.taxDueOn.valid && !q.writtenAgreementOn.any (fun d => !d.valid) &&
     !q.mailedTermination.any (fun d => !d.valid || !q.writtenAgreementOn.any (fun a => a.stamp≤d.stamp)))
  let day := termination q
  let active := q.writtenAgreementOn.isSome
  return ⟨active,waiveCollectionPenalty q,.boardMayAgreeInWriting,
    .agreement q.mutualConsentToModify 0 q.penalty6565 day day.isSome,
    .agreement q.mutualConsentToModify q.penalty6565 0 none false⟩

def planDuty (k : String) : ProcedureRule AgreementEvent PlanEffect
  | .terms q => if k="6832" then installmentAgreement q else none
  | .ledger ongoing opening add payments =>
    if k="6832.5" then some (.onlyWhen ongoing .noDutyHere
         (.statement opening payments.sum ((opening : Int)+add-payments.sum))) else none
  | .offer art3 use outgoing =>
    if k="6832.6" then some (.onlyWhen ((art3 || use) && outgoing) .noDutyHere
            .mailPlainLanguageNoticeAtSameTime) else none

/-- Feed the due date and penalty found in the petition proceeding
    into the later relief test. A still-pending determination stays open. -/
def combinedPlan (appeal : Ordinary) (q : ResolutionPlan) : Option PlanEffect := do
  let .dueWhenFinal due n ← resolve (redetermine "6565") appeal | none
  resolve (planDuty "6832") (.terms {q with taxDueOn:=due,penalty6565:=n})

def agreementFromOrder (offset : Nat) : ResolutionPlan :=
  let due : Date := ⟨2025,10,3⟩
  ⟨due,some (plusDays offset due),false,true,false,false,none,false,24000⟩

set_option maxRecDepth 20000 in
theorem day_45_under_final_order :
  combinedPlan (reportContest true) (agreementFromOrder 45)=some (.agreement false 24000 0 none false) ∧
  combinedPlan (reportContest true) (agreementFromOrder 46)=some (.agreement false 0 24000 none false) ∧
  combinedPlan (reportContest true) {agreementFromOrder 45 with fraud:=true}=
       some (.agreement false 0 24000 none false) := by decide +kernel

theorem incomplete_never_waives (q : ResolutionPlan) (miss : q.performsInFull=false) :
    waiveCollectionPenalty q=false := by simp [waiveCollectionPenalty,miss]

theorem installment_rights (k : String) (x : AgreementEvent) (v : PlanEffect) :
    resolve (planDuty k) x=some v ↔ permits (planDuty k) x v :=
  prescribed_effect (planDuty k) x v
end TaxLaw.ReturnsAndCollectionLaw
