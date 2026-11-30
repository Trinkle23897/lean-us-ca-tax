import TaxLaw.TaxEnforcementProceedings
import TaxLaw.IncomeFraudProvisions
import TaxLaw.PreparerAndCollectorOffenses
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IncomeCriminalGroundsQuestion where
  | ca19701 (facts : IncomeFailure)
  | ca19701x5 (facts : SpousalConsent)
  | ca19705 (facts : FalseIncomeDocument)
  deriving Repr, ToJson, FromJson

def incomeCriminalGroundsPlan : IncomeCriminalGroundsQuestion → Plan Effect
  | .ca19701 x => incomeFailureRows "19701" x
  | .ca19701x5 x => spousalSignatureRows "19701.5" x
  | .ca19705 x => falseIncomeRows "19705" x

abbrev incomeCriminalGroundsRule := readPlan incomeCriminalGroundsPlan
theorem incomeCriminalGrounds_cases (key : String) (x : IncomeCriminalGroundsQuestion) (v : Judgments Effect) :
    resolve (incomeCriminalGroundsRule key) x = some v ↔ permits (incomeCriminalGroundsRule key) x v :=
  prescribed_effect _ _ _

inductive CollectorAndRefundOffensesQuestion where
  | ca19169 (facts : TaxRefundInstruments)
  | ca19712 (facts : TaxRefundInstruments)
  | ca19713 (facts : CollectorViolation)
  | ca19720 (facts : RefundWrongdoing)
  | ca19721 (facts : RefundWrongdoing)
  deriving Repr, ToJson, FromJson

def collectorAndRefundOffensesPlan : CollectorAndRefundOffensesQuestion → Plan Effect
  | .ca19169 x => preparerWarrantRows "19169" x
  | .ca19712 x => preparerWarrantRows "19712" x
  | .ca19713 x => specialCollectorRows "19713" x
  | .ca19720 x => wrongfulRefundRows "19720" x
  | .ca19721 x => wrongfulRefundRows "19721" x

abbrev collectorAndRefundOffensesRule := readPlan collectorAndRefundOffensesPlan
theorem collectorAndRefundOffenses_cases (key : String) (x : CollectorAndRefundOffensesQuestion) (v : Judgments Effect) :
    resolve (collectorAndRefundOffensesRule key) x = some v ↔ permits (collectorAndRefundOffensesRule key) x v :=
  prescribed_effect _ _ _

inductive TaxTrialsAndImmunitiesQuestion where
  | ca19707 (facts : TrialLocation)
  | ca19715 (facts : ConductInjunction)
  | ca19718 (facts : LegalizationStatement)
  | ca19719 (facts : SuspendedExercise)
  deriving Repr, ToJson, FromJson

def taxTrialsAndImmunitiesPlan : TaxTrialsAndImmunitiesQuestion → Plan Effect
  | .ca19707 x => trialLocationRows "19707" x
  | .ca19715 x => conductReliefRows "19715" x
  | .ca19718 x => legalizationRows "19718" x
  | .ca19719 x => insurerActionRows "19719" x

abbrev taxTrialsAndImmunitiesRule := readPlan taxTrialsAndImmunitiesPlan
theorem taxTrialsAndImmunities_cases (key : String) (x : TaxTrialsAndImmunitiesQuestion) (v : Judgments Effect) :
    resolve (taxTrialsAndImmunitiesRule key) x = some v ↔ permits (taxTrialsAndImmunitiesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
