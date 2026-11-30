import TaxLaw.DisposingOfDeferredNotes

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InstallmentsAndNoteTransfersQuery where
  | code453 (x : InstallmentPath)
  | code453A (x : SaleInTwoBooks)
  | code453B (x : AssignmentOfNote)
  | code483 (x : SaleWithoutInterest)
  deriving Repr, FromJson, ToJson

def incomeFromInstalmentSalesPlan : InstallmentsAndNoteTransfersQuery → Plan Effect
  | .code453 x => ⟨"US:453",saleAndResale x⟩
  | .code453A x => ⟨"US:453A",chargeAndPledge x⟩
  | .code453B x => ⟨"US:453B",noteDispositionRules x⟩
  | .code483 x => ⟨"US:483",interestInPurchasePrice x⟩

abbrev incomeFromInstalmentSalesRule := readPlan incomeFromInstalmentSalesPlan
theorem incomeFromInstalmentSales_cases (k : String) (q : InstallmentsAndNoteTransfersQuery) (v : Judgments Effect) :
    resolve (incomeFromInstalmentSalesRule k) q = some v ↔ permits (incomeFromInstalmentSalesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
