import TaxLaw.ReadingEveryParagraph
import TaxLaw.SpecialPayDeductions
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open ExtraPay (Claim)

structure PayTax where
  federalTips : Int
  federalOvertime : Int
  federalAGI : Int
  californiaAGI : Int
  federalTax : Int
  californiaTax : Int
  combined : Int
  deriving Repr,DecidableEq,ToJson

def bothPayTaxes (q : Claim) : Option PayTax := do
  let bill ← (ExtraPay.calculate q).toOption
  return ⟨bill.deduction224,bill.deduction225,bill.owner.federal.line.agi,bill.owner.california.worldAGI,
    bill.owner.federal.line.netTax,bill.owner.california.netTax,bill.owner.netTax⟩

def serviceShift (flsa : Bool) : Claim :=
  let q := ExtraPay.diner true
  {q with head := {q.head with hoursPaid := [⟨flsa,true,false,.entireTimeAndHalf,15000⟩]}}

def bothPayRule (key : String) (q : Claim) : Option (Resolution PayTax) :=
   if key == "US:224" || key == "US:225" then
      (bothPayTaxes q).map fun v => .onlyWhen true v v
   else none

theorem failed_documentation (q : Claim) (missing : ¬q.disjointPaymentsAlreadyInWagesFlsaAndEvidenceConfirmed) :
    bothPayTaxes q = none := by
  have absent : q.disjointPaymentsAlreadyInWagesFlsaAndEvidenceConfirmed = false := by simpa using missing
  simp only [bothPayTaxes,ExtraPay.calculate,absent,Bool.not_false,Bool.true_or,↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem same_wages_different_law :
    bothPayTaxes (serviceShift true) = some ⟨20000,5000,100000,100000,7955,5056,13011⟩ ∧
    bothPayTaxes (serviceShift false) = some ⟨20000,0,100000,100000,9055,5056,14111⟩ :=
    by decide +kernel

theorem payTax_exact (k : String) (x : ExtraPay.Claim) (v : PayTax) :
    resolve (bothPayRule k) x=some v ↔ permits (bothPayRule k) x v :=
  prescribed_effect (bothPayRule k) x v
end TaxLaw.HouseholdCreditsLaw
