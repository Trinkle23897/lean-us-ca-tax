import TaxLaw.ClassGrantsAndReporting

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ChildAccountEvent where
  | sec17509_5 (facts : AccountMovements)
  | secUS_530A (facts : AccountMovements)
  | secUS_6434 (facts : PilotChoice)
  | secUS_128 (facts : ProgramDeposit)
  | secUS_139J (facts : ProtectedLaw.Contributor × Redress.General)
  deriving Repr, ToJson, FromJson

def childAccountPlan : ChildAccountEvent → Plan Effect
  | .sec17509_5 x => ⟨"17509.5",stateMinor x⟩
  | .secUS_530A x => ⟨"US:530A",childAccount530A x⟩
  | .secUS_6434 x => ⟨"US:6434",childPilot6434 x⟩
  | .secUS_128 x => ⟨"US:128",accountProgram128 x⟩
  | .secUS_139J x => ⟨"US:139J",generalContribution x⟩

def childAccountActivityRule := readPlan childAccountPlan
theorem childAccountActivity_cases (k : String) (x : ChildAccountEvent) (v : Judgments Effect) :
    resolve (childAccountActivityRule k) x = some v ↔ permits (childAccountActivityRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
