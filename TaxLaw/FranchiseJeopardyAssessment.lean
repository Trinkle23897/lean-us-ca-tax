import TaxLaw.IncomeJeopardySecurity
import TaxLaw.ExpeditedJeopardyReview
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ThreatenedIncomeCollectionQuestion where
  | ca19081 (facts : IncomeDemand)
  | ca19082 (facts : IncomeDemand)
  | ca19083 (facts : StayOfCollection)
  | ca19086 (facts : IncomeDemand)
  deriving Repr, ToJson, FromJson

def threatenedIncomeCollectionPlan : ThreatenedIncomeCollectionQuestion → Plan RegionalEffect
  | .ca19081 x => jeopardyDemandRows "19081" x
  | .ca19082 x => jeopardyDemandRows "19082" x
  | .ca19083 x => incomeStayRows "19083" x
  | .ca19086 x => jeopardyDemandRows "19086" x

abbrev threatenedIncomeCollectionRule := readPlan threatenedIncomeCollectionPlan
theorem threatenedIncomeCollection_cases (key : String) (x : ThreatenedIncomeCollectionQuestion) (v : Judgments RegionalEffect) :
    resolve (threatenedIncomeCollectionRule key) x = some v ↔ permits (threatenedIncomeCollectionRule key) x v :=
  prescribed_effect _ _ _

inductive ExpeditedIncomeReliefQuestion where
  | ca19084 (facts : JeopardyReview)
  | ca19085 (facts : JeopardyReview)
  deriving Repr, ToJson, FromJson

def expeditedIncomeReliefPlan : ExpeditedIncomeReliefQuestion → Plan Effect
  | .ca19084 x => promptDecisionRows "19084" x
  | .ca19085 x => jeopardyAppealRows "19085" x

abbrev expeditedIncomeReliefRule := readPlan expeditedIncomeReliefPlan
theorem expeditedIncomeRelief_cases (key : String) (x : ExpeditedIncomeReliefQuestion) (v : Judgments Effect) :
    resolve (expeditedIncomeReliefRule key) x = some v ↔ permits (expeditedIncomeReliefRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
