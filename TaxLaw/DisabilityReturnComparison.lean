import TaxLaw.ReadingEveryParagraph
import TaxLaw.OlderAndDisabledCredit
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Subclauses
structure AfterCredit where
  credit : Nat
  federalAGI : Int
  federalTax : Int
  stateTax : Int
  total : Int
  deriving Repr,ToJson,DecidableEq

def disabilityTotals (h : DisabilityHome) : Option AfterCredit := do
  let x ← (twoSchedules h).toOption
  let credit ← x.schedule.credit?
  return ⟨credit,x.filing.federal.line.agi,x.filing.federal.line.netTax,
    x.filing.california.netTax,x.filing.netTax⟩

def disabilityBill (k : String) (q : DisabilityHome) : Option (Resolution AfterCredit) :=
   if k == "US:22" then (disabilityTotals q).map (fun z => .onlyWhen true z z)
   else none

def disabilityOrLeave (disability : Bool) := w2R (!disability) true 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem same_w2_different_credit :
    disabilityTotals (disabilityOrLeave true) = some ⟨38,17000,88,0,88⟩ ∧
    disabilityTotals (disabilityOrLeave false) = some ⟨0,17000,126,0,126⟩ :=
    by decide +kernel

theorem disabilityReturns_exact (k : String) (x : Subclauses.DisabilityHome) (v : AfterCredit) :
    resolve (disabilityBill k) x=some v ↔ permits (disabilityBill k) x v :=
  prescribed_effect (disabilityBill k) x v
end TaxLaw.HouseholdCreditsLaw
