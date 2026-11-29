import TaxLaw.BondOfEmployerGroup
import TaxLaw.Redetermination
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
def nominalAttestation (periodEnd : Date) := Procedure.monthEndAfter periodEnd 2
structure GroupAudit where
 fiscalYearClosed : Date
 quarterEnd : Date
 groupTreatmentAndMostRecentApplicablePeriodsVerified : Bool
 dueAdjustedByApplicableDeadlineRules : Date
 onDay : Date
 gaapOpinionOfIndependentCPASubmittedAsRequired : Bool
 correctAssertionAllWithholdingAndDeposits21_22_24 : Option Date
 independentExaminationSaysFairInMaterialRespects : Option Date
 deriving Repr,ToJson,FromJson
/-- Submission at the end of month six under §301.7705-2(e)(1).
    The applicable annual opinion and any adjusted deadline are verified separately. -/
def dateOfAudit (x : GroupAudit) := Procedure.monthEndAfter x.fiscalYearClosed 6
def validReview (x : GroupAudit) :=
 x.groupTreatmentAndMostRecentApplicablePeriodsVerified &&
 [x.fiscalYearClosed,x.quarterEnd,x.onDay,dateOfAudit x,x.dueAdjustedByApplicableDeadlineRules].all (·.valid)
 && Procedure.monthEndAfter x.fiscalYearClosed 0 == x.fiscalYearClosed &&
 x.quarterEnd.stamp≤x.onDay.stamp && x.quarterEnd.month%3==0 && Procedure.monthEndAfter x.quarterEnd 0 == x.quarterEnd &&
 (nominalAttestation x.quarterEnd).stamp ≤ x.dueAdjustedByApplicableDeadlineRules.stamp &&
 (dateOfAudit x).stamp ≤ x.onDay.stamp &&
 [x.correctAssertionAllWithholdingAndDeposits21_22_24,x.independentExaminationSaysFairInMaterialRespects].all
   (fun f => f.all (fun d => d.valid && x.quarterEnd.stamp≤d.stamp && d.stamp≤x.onDay.stamp))
def madeBy (d : Date) (t : Option Date) := t.any (fun a => a.stamp≤d.stamp)
structure AuditDates where
 lastAudit : Date
 nominal : Date
 failedForQuarterSince : Option Date
 checkedRequirementsMetThroughDay : Bool
 deriving Repr,DecidableEq,ToJson
def reportReview (x : GroupAudit) : Option AuditDates :=
 if !validReview x then none else
 let due:=x.dueAdjustedByApplicableDeadlineRules
 let ok:=x.onDay.stamp<due.stamp || (madeBy due x.correctAssertionAllWithholdingAndDeposits21_22_24 &&
             madeBy due x.independentExaminationSaysFairInMaterialRespects)
 some ⟨dateOfAudit x,nominalAttestation x.quarterEnd,if ok then none else some due,
             x.gaapOpinionOfIndependentCPASubmittedAsRequired && ok⟩
def Delivered (whenDue : Date) (t : Option Date) :=
 ∃ d,t=some d ∧ d.stamp≤whenDue.stamp
theorem failure_from_due_day (x : GroupAudit) (v : AuditDates) :
 reportReview x=some v ↔ validReview x ∧ v.lastAudit=Procedure.monthEndAfter x.fiscalYearClosed 6 ∧
 v.nominal=Procedure.monthEndAfter x.quarterEnd 2 ∧
 (v.failedForQuarterSince=none ∨ v.failedForQuarterSince=some x.dueAdjustedByApplicableDeadlineRules) ∧
 (v.failedForQuarterSince=none ↔ x.onDay.stamp<x.dueAdjustedByApplicableDeadlineRules.stamp ∨
     (Delivered x.dueAdjustedByApplicableDeadlineRules x.correctAssertionAllWithholdingAndDeposits21_22_24 ∧
      Delivered x.dueAdjustedByApplicableDeadlineRules x.independentExaminationSaysFairInMaterialRespects)) ∧
 (v.checkedRequirementsMetThroughDay=true ↔ v.failedForQuarterSince=none ∧ x.gaapOpinionOfIndependentCPASubmittedAsRequired) := by
 have bridge (t : Option Date) (due : Date) : Delivered due t ↔ madeBy due t=true := by
    cases t <;>simp [Delivered,madeBy]
 simp only [bridge]
 unfold reportReview dateOfAudit nominalAttestation
 cases v;grind
def quarterFour (attested : Option Date) : GroupAudit :=
 ⟨⟨2024,6,30⟩,⟨2024,12,31⟩,true,⟨2025,2,28⟩,⟨2025,3,1⟩,true,some ⟨2025,2,26⟩,attested⟩
end TaxLaw.DefinitionLaw
