import TaxLaw.RegularReturn
namespace TaxLaw.AssessCases
open Lean

inductive Task where
  | repaidIncome (facts : Assess.PaidBack)
  | workInStates (facts : Assess.Employment)
  | titleReturn (facts : Assess.Titled)
  | textAssess (facts : Assess.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | repaidIncome (r : Assess.CreditReturn)
  | workInStates (r : Assess.EmploymentResult)
  | titleReturn (r : Assess.FiledTitle)
  | textAssess (r : Assess.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .repaidIncome q => toJson q
    | .workInStates q => toJson q
    | .titleReturn q => toJson q
    | .textAssess q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .repaidIncome x => return .repaidIncome (← Assess.restoredHousehold x)
  | .workInStates x => return .workInStates (← Assess.workYear x)
  | .titleReturn x => return .titleReturn (← Assess.titleReturn x)
  | .textAssess x => return .textAssess (Assess.consequence x)
end TaxLaw.AssessCases
