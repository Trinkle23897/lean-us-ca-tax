import TaxLaw.VeteranScope
namespace TaxLaw.SubclausesCases
open Lean

inductive Task where
  | purposeUse (facts : Subclauses.IndexedUse)
  | pensionR (facts : Subclauses.AnnualR)
  | wagesR (facts : Subclauses.DisabilityHome)
  | injuredOwner (facts : Subclauses.InjuredOwner)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | purposeUse (r : Subclauses.ScopeUse)
  | pensionR (r : Subclauses.ReturnR)
  | wagesR (r : Subclauses.HomeResult)
  | injuredOwner (r : Subclauses.VeteranReturn)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .purposeUse q => toJson q
    | .pensionR q => toJson q
    | .wagesR q => toJson q
    | .injuredOwner q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .purposeUse x => return .purposeUse (Subclauses.scopeUse x)
  | .pensionR x => return .pensionR (← Subclauses.pensionCredit x)
  | .wagesR x => return .wagesR (← Subclauses.twoSchedules x)
  | .injuredOwner x => return .injuredOwner (← Subclauses.veteranAndCredit x)
end TaxLaw.SubclausesCases
