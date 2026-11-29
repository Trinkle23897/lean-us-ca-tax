import TaxLaw.StatePayment
namespace TaxLaw.CostCases
open Lean

inductive Task where
  | delinquency (facts : Additions.LateBoth)
  | prepaymentPenalty (facts : Additions.Regular)
  | guaranteedPlan (facts : Additions.ChoosePlan)
  | estateInstallments (facts : Additions.Inheritance)
  | electronicState (facts : Additions.Electronic)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | delinquency (r : Additions.Bill)
  | prepaymentPenalty (r : Additions.DaysBoth)
  | guaranteedPlan (r : Additions.Promise)
  | estateInstallments (r : Additions.Ceiling)
  | electronicState (r : Additions.WirePair)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .delinquency q => toJson q
    | .prepaymentPenalty q => toJson q
    | .guaranteedPlan q => toJson q
    | .estateInstallments q => toJson q
    | .electronicState q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .delinquency x => return .delinquency (← Additions.combinedLate x)
  | .prepaymentPenalty x => return .prepaymentPenalty (← Additions.estimatePair x)
  | .guaranteedPlan x => return .guaranteedPlan (← Additions.proposal x)
  | .estateInstallments x => return .estateInstallments (← Additions.estatePostpone x)
  | .electronicState x => return .electronicState (← Additions.wirePair x)
end TaxLaw.CostCases
