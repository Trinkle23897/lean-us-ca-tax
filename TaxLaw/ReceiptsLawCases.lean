import TaxLaw.ReceiptVersions
namespace TaxLaw.ReceiptsLawCases
open Lean

inductive Task where
  | compareExes (facts : ReceiptsLaw.Divorce)
  | textReceipts (facts : ReceiptsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | compareExes (r : ReceiptsLaw.Report)
  | textReceipts (r : ReceiptsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .compareExes q => toJson q
    | .textReceipts q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .compareExes x => return .compareExes (← ReceiptsLaw.compareExes x)
  | .textReceipts x => return .textReceipts (ReceiptsLaw.consequence x)
end TaxLaw.ReceiptsLawCases
