import TaxLaw.UsingFederalSpouseDecision
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
def federalEquity (q : JointDeficiency) : ReliefRows :=
  let f := q.equity
  [[guide f.requestedFInForm False "Apply the prescribed equitable relief procedures."],
   [guide (q.applicant.inequitableOnAllFacts ∧ f.cents>0) False "Inequity as to this unpaid tax or deficiency."],
   [guide f.neitherBnorCAvailableForThisRemainder False "Neither alternative remedy is available for this portion."],
   discretionaryRemedy false q,
   [guide f.requestedFInForm False "Apply time limits separately to paid and unpaid portions."],
   [guide (¬f.paid ∧ f.collection6502Open) False "Unpaid claim is within the §6502 collection period."],
   [guide (f.paid ∧ f.refundOrCreditClaimInTime) False "Paid claim is within the refund or credit period."]]

def spouseRegulations : ReliefRows :=
  [[guide True False "Treasury must prescribe necessary regulations."],
   [guide True False "Regulate alternative allocation methods."],
   [guide True False "Provide notice to the other joint filer and opportunity to participate in administrative proceedings."]]

inductive FilerRelief where
 | innocentFederal (calculation : JointDeficiency) (procedure : SpouseProcedure)
 | innocentState (calculation : JointDeficiency) (procedure : SpouseProcedure) (evidence : GrantEvidence)
 deriving Repr, ToJson, FromJson

def assessInnocence : FilerRelief → Plan ReliefAction
 | .innocentFederal q p => ⟨"US:6015", jointReliefRows false q ++ allocationRows false q ++
      reviewRowsUS q p ++ federalEquity q ++ refundSpouseRows false q ++ spouseRegulations⟩
 | .innocentState q p t => ⟨"18533", jointReliefRows true q ++ allocationRows true q ++
      reviewRowsCA q p ++ refundSpouseRows true q ++ stateReliefTail q p t⟩

set_option maxRecDepth 20000 in
theorem pending_in_statute (q : JointDeficiency) (p : SpouseProcedure) (t : GrantEvidence) :
    claimAt (decidePlan (assessInnocence (.innocentState q p t))) 58 0 =
        some (.enacted (.guidance "FTB cannot deny in whole or part before federal action is final.")) ↔
      q.applicant.jointReturn ∧ (federalEvidence q p t).stateRequest ∧ shownBeforeDecision p t ∧
       ¬t.federalActionFinal := by
  rw [decision_at, ←matching_pending_bars_denial]
  let text := "FTB cannot deny in whole or part before federal action is final."
  change some (judge (guide (federalStatusInState q p t).mayNotDenyYet False text)) =
    some (.enacted (.guidance text)) ↔ _
  rw [Option.some_inj,(three_judgments _ _).1]
  simp only [guide,clause,not_false_eq_true,and_true]

-- A late payment does not restart the traditional election window.
-- Distinct applications under (f) may still be possible.
def residualExample (paid : Bool) : JointDeficiency :=
   let q := spouseExample 11
   {q with
     applicant:={q.applicant with election:=⟨2030,3,15⟩}
     equity:=⟨45000,paid,true,false,true,true,false,true,false⟩}

theorem late_residual :
  let paid := spouseRemedy false (residualExample true)
  let unpaid := spouseRemedy false (residualExample false)
  paid.capC=none ∧ unpaid.mandatoryBPlusAttributableAmounts=0 ∧
  paid.equitableFDiscretionPossible=false ∧ unpaid.equitableFDiscretionPossible=true :=
   by decide +kernel

def lateClaim (paid : Bool) : FilerRelief :=
   .innocentFederal (residualExample paid)
       {spouseWaiting with today:=⟨2030,4,1⟩,notifiedOtherOfClaim:=none}

abbrev FilerReliefOutcome := Judgments ReliefAction
abbrev spousalReviewRule := readPlan assessInnocence

theorem spousalReview_cases (k : String) (x : FilerRelief) (v : FilerReliefOutcome) :
    resolve (spousalReviewRule k) x=some v ↔ permits (spousalReviewRule k) x v :=
  prescribed_effect (spousalReviewRule k) x v
end TaxLaw.CodeConstructionLaw
