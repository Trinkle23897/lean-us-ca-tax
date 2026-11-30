import TaxLaw.SeparateReturnsAmendedTogether
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (refund18528 commonRefundDate penalty)
open California (Date)

inductive ChangedFiling where
 | replacementReturns (caseFile : SwitchReturns)
 | oldElection (caseFile : SwitchReturns)
 | deceasedAmendment (caseFile : SwitchReturns)
 | stateElectionBars (caseFile : SwitchReturns)
 | refundCodeDate (caseFile : SwitchReturns)
 | assessmentCodeDate (caseFile : SwitchReturns)
 | actualJointDate (caseFile : SwitchReturns)
 | largerJointBill (caseFile : SwitchReturns)
 | formerSeparate (caseFile : SwitchReturns)
 deriving Repr, ToJson, FromJson

def penaltyRows (q : SwitchReturns) : JointRows :=
  let a := q.amountsCents
  let base := a.joint-a.priorTotal
  let active := switched true q ∧ 0<base
  [[direction active False "Apply to the total excess of joint tax over both separate returns.",
    direction (active ∧ (penalty a).isNone) False "Resolve coexisting negligence and fraud findings."],
   [clause (active ∧ a.negligentOrDisregard) a.fraudulent
       (.replacesAdditionCentsFraction (20*base) 100)],
   [clause (active ∧ a.fraudulent) a.negligentOrDisregard
       (.replacesAdditionCentsFraction (75*base) 100)]]

def changedFiling : ChangedFiling → Plan JointEffect
 | .replacementReturns q => ⟨"18522",[originalRows true q ++
     [direction (q.election.x.separateFiledAndJointWasPermissible ∧ q.election.x.filingPeriodExpired)
       False "California requires an actual federal joint return under §6013(b)."]]⟩
 | .oldElection q => sentence "18523" (irrevocable true q)
 | .deceasedAmendment q => sentence "18524" (executorSignature q)
 | .stateElectionBars q => ⟨"18526",barRows true q⟩
 | .refundCodeDate q => sentence "18527" (refundThreshold true q)
 | .assessmentCodeDate q =>
    let d := datedSwitch q
    ⟨"18528",assessmentRows true q ++
       [[clause (switched true q) False (.designatedDate "§18528(b) refund filing" (refund18528 d)),
         direction (switched true q ∧ (commonRefundDate d).isNone) False
           "Reconcile the two different refund dates prescribed in §§18527 and 18528(b)."]]⟩
 | .actualJointDate q => sentence "18529" (includeYearAfter true q)
 | .largerJointBill q => ⟨"18530",penaltyRows q⟩
 | .formerSeparate q => sentence "18531" (separateRemains true q)

def linkFederalChange (us ca : SwitchReturns) : SwitchReturns :=
  {ca with election := {ca.election with
    federalJointMade6013b := switched false us && us.election.x.requested.stamp ≤ ca.election.x.requested.stamp}}

theorem both_changes_in_time (us ca : SwitchReturns)
     (done : switched true (linkFederalChange us ca)) :
     switched false us ∧ withinSwitch false us ∧ withinSwitch true ca := by
  have ⟨made,due⟩ := state_switch_needs_actual_federal _ done
  change withinSwitch true ca at due
  simp only [linkFederalChange,Bool.and_eq_true] at made
  refine ⟨made.1,?_,due⟩
  simp only [switched,canSwitch,Bool.and_eq_true] at made
  grind

theorem competing_dates (q : SwitchReturns) :
  commonRefundDate (datedSwitch q) = none ↔
  q.election.x.originalDue.stamp < (q.lastTimelySeparate.getD q.election.x.originalDue).stamp :=
  Returns.refund_review (datedSwitch q)

def federalWindow (next : Bool) := switchedOn ⟨2029,4,if next then 18 else 17⟩
def stateWindow (next : Bool) := linkFederalChange (federalWindow next) (switchedOn ⟨2030,4,15⟩)

-- Nominal April 15, 2029 falls on Sunday. April 16 is supplied as a
-- holiday at the federal filing place. No extension restarts the period.
theorem changed_by_one_day :
    switched true (stateWindow false)=true ∧ switched true (stateWindow true)=false ∧
    withinSwitch true (stateWindow true)=true ∧
    Returns.carryPayment (stateWindow false).election=705000 := by decide +kernel

def laterRefund : SwitchReturns :=
  {stateWindow false with lastSeparate:=⟨2026,7,1⟩, lastTimelySeparate:=some ⟨2026,7,1⟩}

def widowNoSignature : SwitchReturns :=
  let b := stateWindow false
  {b with election:={b.election with x:={b.election.x with deceased:=true}}}

abbrev ChangedFilingOutcome := Judgments JointEffect
abbrev amendedStateRule := readPlan changedFiling

theorem amendedState_cases (k : String) (x : ChangedFiling) (v : ChangedFilingOutcome) :
    resolve (amendedStateRule k) x=some v ↔ permits (amendedStateRule k) x v :=
  prescribed_effect (amendedStateRule k) x v
end TaxLaw.CodeConstructionLaw
