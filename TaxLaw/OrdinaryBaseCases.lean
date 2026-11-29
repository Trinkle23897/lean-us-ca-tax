import TaxLaw.OrdinaryStatus
namespace TaxLaw.OrdinaryBaseCases
open Lean

inductive Task where
  | awardsLedger (facts : OrdinaryBase.FeeBook)
  | schoolStaff (facts : OrdinaryBase.Jobs)
  | auditedGross (facts : OrdinaryBase.Book)
  | age65Day (facts : OrdinaryBase.Seniors)
  | elderSupport (facts : OrdinaryBase.Elder)
  | divorcedCustody (facts : OrdinaryBase.DecreeYear)
  | spousalInterest (facts : OrdinaryBase.InterestRecord)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | awardsLedger (r : OrdinaryBase.CalculatedClaims)
  | schoolStaff (r : OrdinaryBase.SchoolYear)
  | auditedGross (r : OrdinaryBase.LedgerTax)
  | age65Day (r : OrdinaryBase.SeniorTax)
  | elderSupport (r : OrdinaryBase.ElderResult)
  | divorcedCustody (r : OrdinaryBase.DecreeResult)
  | spousalInterest (r : OrdinaryBase.AmendedPair)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .awardsLedger q => toJson q
    | .schoolStaff q => toJson q
    | .auditedGross q => toJson q
    | .age65Day q => toJson q
    | .elderSupport q => toJson q
    | .divorcedCustody q => toJson q
    | .spousalInterest q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .awardsLedger x => return .awardsLedger (← OrdinaryBase.litigant x)
  | .schoolStaff x => return .schoolStaff (← OrdinaryBase.teacherTaxes x)
  | .auditedGross x => return .auditedGross (← OrdinaryBase.jointBooks x)
  | .age65Day x => return .age65Day (← OrdinaryBase.ageChecked x)
  | .elderSupport x => return .elderSupport (← OrdinaryBase.patientReturn x)
  | .divorcedCustody x => return .divorcedCustody (← OrdinaryBase.divorcePair x)
  | .spousalInterest x => return .spousalInterest (← OrdinaryBase.resolveInterest x)
end TaxLaw.OrdinaryBaseCases
