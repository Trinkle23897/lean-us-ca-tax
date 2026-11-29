import TaxLaw.StatementPair
namespace TaxLaw.ActorsCases
open Lean

inductive Task where
  | passThroughFine (facts : Preparers.Nonfiling)
  | preparerClaims (facts : Preparers.Position)
  | preparerDuty (facts : Preparers.Failures)
  | assetNotice (facts : Preparers.AttachedAssets)
  | omittedDisclosure (facts : Preparers.BothDisclose)
  | tenderProtection (facts : Preparers.Dispute)
  | informationYear (facts : Preparers.ReportingYear)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | passThroughFine (r : Preparers.Entity)
  | preparerClaims (r : Preparers.Compared)
  | preparerDuty (r : Preparers.FeeComparison)
  | assetNotice (r : Preparers.PersonalAbroad)
  | omittedDisclosure (r : Preparers.DisclosureResult)
  | tenderProtection (r : Preparers.TwoVenues)
  | informationYear (r : Preparers.AnnualFine)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .passThroughFine q => toJson q
    | .preparerClaims q => toJson q
    | .preparerDuty q => toJson q
    | .assetNotice q => toJson q
    | .omittedDisclosure q => toJson q
    | .tenderProtection q => toJson q
    | .informationYear q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .passThroughFine x => return .passThroughFine (← Preparers.businessReturns x)
  | .preparerClaims x => return .preparerClaims (← Preparers.assess x)
  | .preparerDuty x => return .preparerDuty (← Preparers.fees x)
  | .assetNotice x => return .assetNotice (← Preparers.statements x)
  | .omittedDisclosure x => return .omittedDisclosure (← Preparers.compare x)
  | .tenderProtection x => return .tenderProtection (← Preparers.dispute x)
  | .informationYear x => return .informationYear (← Preparers.doubled x)
end TaxLaw.ActorsCases
