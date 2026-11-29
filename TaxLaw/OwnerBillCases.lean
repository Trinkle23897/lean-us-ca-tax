import TaxLaw.OwnerChecks
import TaxLaw.PercentageExamples
namespace TaxLaw.OwnerBillCases
open Lean

inductive Task where
  | ownerAndCompany (facts : OwnerBill.Facts)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | ownerAndCompany (r : OwnerBill.Result)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .ownerAndCompany q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .ownerAndCompany x => return .ownerAndCompany (← OwnerBill.file x)
end TaxLaw.OwnerBillCases
