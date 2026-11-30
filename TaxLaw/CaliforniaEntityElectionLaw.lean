import TaxLaw.ElectiveBusinessPayments
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PteEntityDefinitionQuestion where
  | ca19902 (facts : PteLedger.Annual)
  | ca19912 (facts : PteLedger.Annual)
  deriving Repr, ToJson, FromJson

def pteEntityDefinitionPlan : PteEntityDefinitionQuestion → Plan Effect
  | .ca19902 x => pteClassRows "19902" x
  | .ca19912 x => pteClassRows "19912" x

abbrev pteEntityDefinitionRule := readPlan pteEntityDefinitionPlan
theorem pteEntityDefinition_cases (key : String) (x : PteEntityDefinitionQuestion) (v : Judgments Effect) :
    resolve (pteEntityDefinitionRule key) x = some v ↔ permits (pteEntityDefinitionRule key) x v :=
  prescribed_effect _ _ _

inductive PteElectiveIncomeQuestion where
  | ca19900 (facts : PteLedger.Annual)
  | ca19910 (facts : PteLedger.Annual)
  deriving Repr, ToJson, FromJson

def pteElectiveIncomePlan : PteElectiveIncomeQuestion → Plan Effect
  | .ca19900 x => pteElectionRows "19900" x
  | .ca19910 x => pteElectionRows "19910" x

abbrev pteElectiveIncomeRule := readPlan pteElectiveIncomePlan
theorem pteElectiveIncome_cases (key : String) (x : PteElectiveIncomeQuestion) (v : Judgments Effect) :
    resolve (pteElectiveIncomeRule key) x = some v ↔ permits (pteElectiveIncomeRule key) x v :=
  prescribed_effect _ _ _

inductive PteEntityInstallmentsQuestion where
  | ca19904 (facts : ElectiveTaxPayments)
  | ca19914 (facts : ElectiveTaxPayments)
  deriving Repr, ToJson, FromJson

def pteEntityInstallmentsPlan : PteEntityInstallmentsQuestion → Plan Effect
  | .ca19904 x => electionDepositRows "19904" x
  | .ca19914 x => electionDepositRows "19914" x

abbrev pteEntityInstallmentsRule := readPlan pteEntityInstallmentsPlan
theorem pteEntityInstallments_cases (key : String) (x : PteEntityInstallmentsQuestion) (v : Judgments Effect) :
    resolve (pteEntityInstallmentsRule key) x = some v ↔ permits (pteEntityInstallmentsRule key) x v :=
  prescribed_effect _ _ _

inductive PteStatutoryWindowsQuestion where
  | ca19906 (facts : MembersLaw.Events)
  | ca19916 (facts : MembersLaw.Events)
  deriving Repr, ToJson, FromJson

def pteStatutoryWindowsPlan : PteStatutoryWindowsQuestion → Plan Effect
  | .ca19906 x => pteTerminationRows "19906" x
  | .ca19916 x => pteTerminationRows "19916" x

abbrev pteStatutoryWindowsRule := readPlan pteStatutoryWindowsPlan
theorem pteStatutoryWindows_cases (key : String) (x : PteStatutoryWindowsQuestion) (v : Judgments Effect) :
    resolve (pteStatutoryWindowsRule key) x = some v ↔ permits (pteStatutoryWindowsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
