import TaxLaw.ReimbursementCredit
namespace TaxLaw.HealthPlansCases
open Lean

inductive Task where
  | maternityPlan (facts : HealthPlans.StayTax)
  | surpriseCost (facts : HealthPlans.Bill)
  | employerSilver (facts : HealthPlans.CoveredInput)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | maternityPlan (r : HealthPlans.StayResult)
  | surpriseCost (r : HealthPlans.ProtectedSplit)
  | employerSilver (r : HealthPlans.CoveredOutput)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .maternityPlan q => toJson q
    | .surpriseCost q => toJson q
    | .employerSilver q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .maternityPlan x => return .maternityPlan (← HealthPlans.stayTax x)
  | .surpriseCost x => return .surpriseCost (← HealthPlans.allocate x)
  | .employerSilver x => return .employerSilver (← HealthPlans.calculateBenefit x)
end TaxLaw.HealthPlansCases
