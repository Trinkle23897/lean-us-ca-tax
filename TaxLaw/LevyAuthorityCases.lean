import TaxLaw.RateElections
namespace TaxLaw.LevyAuthorityCases
open Lean

inductive Task where
  | localLien (facts : LevyAuthority.Lien)
  | recordLien (facts : LevyAuthority.Certificate)
  | timeShares (facts : LevyAuthority.Project)
  | emergencyRate (facts : LevyAuthority.Emergency)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | localLien (r : LevyAuthority.Outcome)
  | recordLien (r : LevyAuthority.Status)
  | timeShares (r : LevyAuthority.Schedule)
  | emergencyRate (r : LevyAuthority.EmergencyResult)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .localLien q => toJson q
    | .recordLien q => toJson q
    | .timeShares q => toJson q
    | .emergencyRate q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .localLien x => return .localLien (← LevyAuthority.generalLien x)
  | .recordLien x => return .recordLien (← LevyAuthority.certificateOn x)
  | .timeShares x => return .timeShares (← LevyAuthority.timeRoll x)
  | .emergencyRate x => return .emergencyRate (LevyAuthority.emergencyRelief x)
end TaxLaw.LevyAuthorityCases
