import TaxLaw.HazardousFeeArrears
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PeriodDelinquencyQuestion where
  | ca30281 (facts : DelinquentReturn)
  | ca32252 (facts : DelinquentReturn)
  | ca38451 (facts : DelinquentReturn)
  | ca40101 (facts : DelinquentReturn)
  | ca41095 (facts : DelinquentReturn)
  | ca43155 (facts : DelinquentReturn)
  | ca45153 (facts : DelinquentReturn)
  | ca46154 (facts : DelinquentReturn)
  | ca50112 (facts : DelinquentReturn)
  | ca55042 (facts : DelinquentReturn)
  | ca60207 (facts : DelinquentReturn)
  | ca7655 (facts : DelinquentReturn)
  | ca8876 (facts : DelinquentReturn)
  | ca6591 (facts : DelinquentReturn)
  deriving Repr, ToJson, FromJson

def periodDelinquencyPlan : PeriodDelinquencyQuestion → Plan Effect
  | .ca30281 x => delinquencyRows "30281" "30201" x
  | .ca32252 x => delinquencyRows "32252" "32271" x
  | .ca38451 x => delinquencyRows "38451" "38411" x
  | .ca40101 x => delinquencyRows "40101" "40071" x
  | .ca41095 x => delinquencyRows "41095" "41070" x
  | .ca43155 x => delinquencyRows "43155" "43201" x
  | .ca45153 x => delinquencyRows "45153" "45201" x
  | .ca46154 x => delinquencyRows "46154" "46201" x
  | .ca50112 x => delinquencyRows "50112" "50113" x
  | .ca55042 x => delinquencyRows "55042" "55061" x
  | .ca60207 x => delinquencyRows "60207" "60310" x
  | .ca7655 x => delinquencyRows "7655" "7670" x
  | .ca8876 x => delinquencyRows "8876" "8776" x
  | .ca6591 x => delinquencyRows "6591" "6481" x

abbrev periodDelinquencyRule := readPlan periodDelinquencyPlan
theorem periodDelinquency_cases (key : String) (x : PeriodDelinquencyQuestion) (v : Judgments Effect) :
    resolve (periodDelinquencyRule key) x = some v ↔ permits (periodDelinquencyRule key) x v :=
  prescribed_effect _ _ _

inductive WasteInstallmentsQuestion where
  | ca43152x7 (facts : GenerationAccount)
  | ca43155x01 (facts : GenerationAccount)
  deriving Repr, ToJson, FromJson

def wasteInstallmentsPlan : WasteInstallmentsQuestion → Plan Effect
  | .ca43152x7 x => generationDueRows "43152.7" x
  | .ca43155x01 x => handlingArrearsRows "43155.01" x

abbrev wasteInstallmentsRule := readPlan wasteInstallmentsPlan
theorem wasteInstallments_cases (key : String) (x : WasteInstallmentsQuestion) (v : Judgments Effect) :
    resolve (wasteInstallmentsRule key) x = some v ↔ permits (wasteInstallmentsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
