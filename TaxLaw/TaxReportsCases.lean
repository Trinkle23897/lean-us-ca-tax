import TaxLaw.PlanInformation
namespace TaxLaw.TaxReportsCases
open Lean

inductive Task where
  | networkIncome (facts : ReturnsData.SideBusiness)
  | payerReports (facts : ReturnsData.Parallel)
  | ownerTimes (facts : ReturnsData.Pair)
  | taxChanges (facts : ReturnsData.Revision)
  | returnRecords (facts : ReturnsData.MediaReview)
  | realtyNotice (facts : ReturnsData.Closing)
  | foreignGifts (facts : ReturnsData.Imports)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | networkIncome (r : ReturnsData.Fees)
  | payerReports (r : ReturnsData.Results)
  | ownerTimes (r : ReturnsData.Deadlines)
  | taxChanges (r : ReturnsData.CalendarResult)
  | returnRecords (r : ReturnsData.Files)
  | realtyNotice (r : ReturnsData.ClosedSale)
  | foreignGifts (r : ReturnsData.Findings)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .networkIncome q => toJson q
    | .payerReports q => toJson q
    | .ownerTimes q => toJson q
    | .taxChanges q => toJson q
    | .returnRecords q => toJson q
    | .realtyNotice q => toJson q
    | .foreignGifts q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .networkIncome x => return .networkIncome (← ReturnsData.paidThroughPlatform x)
  | .payerReports x => return .payerReports (← ReturnsData.annualIncome x)
  | .ownerTimes x => return .ownerTimes (← ReturnsData.ownerCopies x)
  | .taxChanges x => return .taxChanges (← ReturnsData.changeTrigger x)
  | .returnRecords x => return .returnRecords (← ReturnsData.inspectRule x)
  | .realtyNotice x => return .realtyNotice (← ReturnsData.legalClosing x)
  | .foreignGifts x => return .foreignGifts (← ReturnsData.externalGifts x)
end TaxLaw.TaxReportsCases
