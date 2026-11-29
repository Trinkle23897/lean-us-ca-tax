import TaxLaw.RestrictedTransfers
namespace TaxLaw.ShareCases
open Lean

inductive Task where
  | countyLedger (facts : Allot.StateShare)
  | countyAdjust (facts : Allot.Correction)
  | pensionCharter (facts : Allot.Levy)
  | countyEquity (facts : Allot.City)
  | electricShare (facts : Allot.PowerTax)
  | schoolShift (facts : Allot.Shift)
  | permitCity (facts : Allot.Funding)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | countyLedger (r : Allot.Period)
  | countyAdjust (r : Allot.Corrected)
  | pensionCharter (r : Allot.RateOK)
  | countyEquity (r : Allot.Allocation)
  | electricShare (r : Allot.Power)
  | schoolShift (r : Allot.Educational)
  | permitCity (r : Allot.Entitlement)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .countyLedger q => toJson q
    | .countyAdjust q => toJson q
    | .pensionCharter q => toJson q
    | .countyEquity q => toJson q
    | .electricShare q => toJson q
    | .schoolShift q => toJson q
    | .permitCity q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .countyLedger x => return .countyLedger (← Allot.collect x)
  | .countyAdjust x => return .countyAdjust (← Allot.applyAudit x)
  | .pensionCharter x => return .pensionCharter (← Allot.pension x)
  | .countyEquity x => return .countyEquity (← Allot.equity x)
  | .electricShare x => return .electricShare (← Allot.deliver x)
  | .schoolShift x => return .schoolShift (← Allot.earmark x)
  | .permitCity x => return .permitCity (← Allot.fees x)
end TaxLaw.ShareCases
