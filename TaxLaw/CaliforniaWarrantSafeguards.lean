import TaxLaw.WarrantProperty
import TaxLaw.FinancialRecordSystem
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive WarrantSaleRestrictionsQuestion where
  | ca19236 (facts : WarrantLevy)
  deriving Repr, ToJson, FromJson

def warrantSaleRestrictionsPlan : WarrantSaleRestrictionsQuestion → Plan Effect
  | .ca19236 x => warrantPropertyRows "19236" x

abbrev warrantSaleRestrictionsRule := readPlan warrantSaleRestrictionsPlan
theorem warrantSaleRestrictions_cases (key : String) (x : WarrantSaleRestrictionsQuestion) (v : Judgments Effect) :
    resolve (warrantSaleRestrictionsRule key) x = some v ↔ permits (warrantSaleRestrictionsRule key) x v :=
  prescribed_effect _ _ _

inductive InstitutionDataExchangeQuestion where
  | ca19266 (facts : FinancialRecordExchange)
  deriving Repr, ToJson, FromJson

def institutionDataExchangePlan : InstitutionDataExchangeQuestion → Plan Effect
  | .ca19266 x => financialRecordRows "19266" x

abbrev institutionDataExchangeRule := readPlan institutionDataExchangePlan
theorem institutionDataExchange_cases (key : String) (x : InstitutionDataExchangeQuestion) (v : Judgments Effect) :
    resolve (institutionDataExchangeRule key) x = some v ↔ permits (institutionDataExchangeRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
