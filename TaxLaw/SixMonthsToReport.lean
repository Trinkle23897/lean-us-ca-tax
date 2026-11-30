import TaxLaw.ChangeAcrossReturnYears
import TaxLaw.JointFilingAndWageBill
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
inductive FederalCorrection where
 | changesToReport (change : AdjustmentNotice)
 | timelyFederalChange (change : AdjustmentNotice)
 | lateFederalChange (change : AdjustmentNotice)
 | refundAfterChange (change : AdjustmentNotice)
 deriving Repr, ToJson, FromJson

def timelyCutoff : AdjustmentLimit → Option Date
 | .timely d => d
 | _ => none

def lateCutoff : AdjustmentLimit → Option Date
 | .late d => d
 | _ => none

def changesAndRelief : FederalCorrection → Plan MediaEffect
 | .changesToReport q =>
   let required := changeToReport q
   let amended := isAmended q
   ⟨"18622",[
      [clause required amended (.deadline "Report adjustments or US contract renegotiation" (reportChangeBy q)),
       media required amended "Concede correctness or specify error as to each final determination."],
      [clause (required ∧ amended) False (.deadline "File amended California return with required information" (reportChangeBy q))],
      [media required false "Supply detail sufficient to compute the California tax change in prescribed form and manner.",
       media (required && personallyOnTime q) false "Taxpayer submitted adequate report on time."],
      [clause (q.event = .finalIRSAssessment6203) False (.deadline "IRS examination assessment under §6203" (some q.effective))]]⟩
 | .timelyFederalChange q =>
    let d := timelyCutoff (assessmentLimit q)
    ⟨"19059",[
      [clause (d.isSome ∧ authorityChange q) False (.deadline "Mail resulting proposed assessment" d)],
      [clause (d.isSome ∧ isAmended q) False
         (.deadline "Mail resulting proposed assessment exceeding self-assessed amended tax" d)]]⟩
 | .lateFederalChange q =>
    let result := assessmentLimit q
    let d := lateCutoff result
    ⟨"19060",[
      [media (result == .anyTime) false "May mail deficiency notice resulting from the adjustment at any time."],
      [clause d.isSome False (.deadline "Four years from sufficient late report" d)]]⟩
 | .refundAfterChange q =>
    let partnership := q.event == .partnershipTax18622_5c1
    let applicable := q.effective.valid && q.effective.year≥2002 && (authorityChange q || partnership)
    ⟨"19311",[
      [clause applicable False (.deadline "File claim attributable to the determination"
          (businessDayCA q (claimantEnd q)))],
      [clause applicable False (.deadline "FTB may credit, refund or send notice of proposed overpayment"
          (businessDayCA q (authorityClaimEnd q)))],
      [media applicable false "Amended periods apply regardless of year to determinations final from January 1, 2002."],
      [media partnership false "The §18622.5(c)(1) partnership takes the claimant's place."]]⟩

def fromWages (original revised : WageJoint) (date : Date) : Option (Bool × Bool × Bool) := do
  let first ← wageDutyBill original
  let second ← wageDutyBill revised
  let year := second.stateNet-first.stateNet
  let report := {exampleCorrection with effective:=date,event:=.filedFederalAmendment,caTaxChanges:=[year]}
  return (first.californiaIncomeRequired18501,second.californiaIncomeRequired18501,changeToReport report)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem no_amended_tax_increase :
   fromWages ⟨18000,18711⟩ ⟨18000,18712⟩ ⟨2027,10,12⟩=some (false,true,false) := by
   decide +kernel

abbrev FederalCorrectionOutcome := Judgments MediaEffect
abbrev postAssessmentRule := readPlan changesAndRelief

theorem postAssessment_cases (k : String) (x : FederalCorrection) (v : FederalCorrectionOutcome) :
    resolve (postAssessmentRule k) x=some v ↔ permits (postAssessmentRule k) x v :=
  prescribed_effect (postAssessmentRule k) x v
end TaxLaw.CodeConstructionLaw
