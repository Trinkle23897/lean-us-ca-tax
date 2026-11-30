import TaxLaw.RestitutionCollection
import TaxLaw.CivilFeeAwards
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive MerchantUtilityAuditQuestion where
  | ca7076v2003871 (facts : ManagedFile)
  | ca7076x1 (facts : ManagedFile)
  | ca7076x2 (facts : ManagedFile)
  | ca7076x3 (facts : String)
  | ca7076x4 (facts : ManagedFile)
  | ca40177 (facts : ManagedFile)
  | ca40177x1 (facts : ManagedFile)
  | ca40177x2 (facts : ManagedFile)
  deriving Repr, ToJson, FromJson

def merchantUtilityAuditPlan : MerchantUtilityAuditQuestion → Plan Effect
  | .ca7076v2003871 x => administerRows "CA:7076@RTC7076.2003871" salesManagedScope x
  | .ca7076x1 x => eligibilityRows "7076.1" salesManagedScope x
  | .ca7076x2 x => checklistRows "7076.2" salesManagedScope x
  | .ca7076x3 x => retainedRows "7076.3" salesInspectionScope x
  | .ca7076x4 x => finalAuditRows "7076.4" salesManagedScope x
  | .ca40177 x => administerRows "40177" utilityManagedScope x
  | .ca40177x1 x => eligibilityRows "40177.1" utilityManagedScope x
  | .ca40177x2 x => checklistRows "40177.2" utilityManagedScope x

abbrev merchantUtilityAuditRule := readPlan merchantUtilityAuditPlan
theorem merchantUtilityAudit_cases (key : String) (x : MerchantUtilityAuditQuestion) (v : Judgments Effect) :
    resolve (merchantUtilityAuditRule key) x = some v ↔ permits (merchantUtilityAuditRule key) x v :=
  prescribed_effect _ _ _

inductive CriminalCourtBalanceQuestion where
  | ca19722 (facts : RestitutionAccount)
  | ca30483 (facts : RestitutionAccount)
  | ca60709 (facts : RestitutionAccount)
  | ca7157 (facts : RestitutionAccount)
  | ca8407 (facts : RestitutionAccount)
  deriving Repr, ToJson, FromJson

def criminalCourtBalancePlan : CriminalCourtBalanceQuestion → Plan Effect
  | .ca19722 x => restitutionOrderRows "19722" "section 19255" x
  | .ca30483 x => restitutionOrderRows "30483" "chapter 5" x
  | .ca60709 x => restitutionOrderRows "60709" "chapter 7" x
  | .ca7157 x => restitutionOrderRows "7157" "chapter 6" x
  | .ca8407 x => restitutionOrderRows "8407" "chapter 6" x

abbrev criminalCourtBalanceRule := readPlan criminalCourtBalancePlan
theorem criminalCourtBalance_cases (key : String) (x : CriminalCourtBalanceQuestion) (v : Judgments Effect) :
    resolve (criminalCourtBalanceRule key) x = some v ↔ permits (criminalCourtBalanceRule key) x v :=
  prescribed_effect _ _ _

inductive CivilProceedingCostsQuestion where
  | ca19717 (facts : CivilCostClaim)
  | ca7156 (facts : CivilCostClaim)
  deriving Repr, ToJson, FromJson

def civilProceedingCostsPlan : CivilProceedingCostsQuestion → Plan Effect
  | .ca19717 x => civilCostRows "19717" true x
  | .ca7156 x => civilCostRows "7156" false x

abbrev civilProceedingCostsRule := readPlan civilProceedingCostsPlan
theorem civilProceedingCosts_cases (key : String) (x : CivilProceedingCostsQuestion) (v : Judgments Effect) :
    resolve (civilProceedingCostsRule key) x = some v ↔ permits (civilProceedingCostsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
