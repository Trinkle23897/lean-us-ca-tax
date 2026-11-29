import TaxLaw.CourtProceeding
namespace TaxLaw.CourtCases
open Lean

inductive Task where
  | legalPrivacy (facts : Proceedings.Incident)
  | debtCertification (facts : Proceedings.IndividualDebt)
  | declaratory (facts : Proceedings.Pleading)
  | smallTrial (facts : Proceedings.Trial)
  | noticeOfAppeal (facts : Proceedings.Appeal)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | legalPrivacy (r : Proceedings.IncidentResult)
  | debtCertification (r : Proceedings.Certificate)
  | declaratory (r : Proceedings.CourtScreen)
  | smallTrial (r : Proceedings.ProcedureResult)
  | noticeOfAppeal (r : Proceedings.ReviewResult)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .legalPrivacy q => toJson q
    | .debtCertification q => toJson q
    | .declaratory q => toJson q
    | .smallTrial q => toJson q
    | .noticeOfAppeal q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .legalPrivacy x => return .legalPrivacy (← Proceedings.breach x)
  | .debtCertification x => return .debtCertification (← Proceedings.certificate x)
  | .declaratory x => return .declaratory (← Proceedings.filing x)
  | .smallTrial x => return .smallTrial (← Proceedings.trialProcedure x)
  | .noticeOfAppeal x => return .noticeOfAppeal (← Proceedings.review x)
end TaxLaw.CourtCases
