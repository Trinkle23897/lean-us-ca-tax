import TaxLaw.ForeignBranchAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
abbrev TwoBranchTaxes := International.CombinedBranch
structure CombinedBranchBooks where
  branch : BranchAccounts
  business : International.ForeignProfit
  passive : International.Passive
  stock : International.RealShare
  californiaNet : Int
  deductibleState : Corp.StateDeduction
  fullFranchiseYearReconciledNoOtherTaxesOrCredits : Bool
  deriving Repr, ToJson, FromJson
def returnWithBranch (x : CombinedBranchBooks) : Option International.CombinedBranch := do
  let b := x.branch
  guard (b.foreignCorporation && !b.internationalOrganization && b.usBusinessOrDeemedECI &&
    branchBooksValid b && x.fullFranchiseYearReconciledNoOtherTaxesOrCredits)
  (International.corporateBranch ⟨x.business,x.passive,branchBasis884 b,x.stock,x.californiaNet,x.deductibleState,true⟩).toOption
def foreignCompanyPairRule (k : String) (q : CombinedBranchBooks) : Option (Resolution International.CombinedBranch) :=
  if ["US:11","US:882","US:884","US:897","23151"].contains k then
    (returnWithBranch q).map (fun v => .onlyWhen true v v) else none
theorem foreignCompanyPair_cases (k : String) (q : CombinedBranchBooks) (v : International.CombinedBranch) :
    resolve (foreignCompanyPairRule k) q = some v ↔ permits (foreignCompanyPairRule k) q v :=
  prescribed_effect _ _ _
def withRentalStock (value : Nat) : CombinedBranchBooks :=
  let x := International.foreignStock 501
  ⟨foreignBranchBalance value,x.trading,x.received,x.transferred,x.independentCANetAfterAllAllocations,
    x.deductibleAllocableState,true⟩
def rentalStockAmounts (unqualified : Nat) :=
  (returnWithBranch (withRentalStock unqualified)).map (fun x =>
    (x.eciStock,x.section884.dividendEquivalent,x.federal,x.california))
set_option maxRecDepth 100000 in
theorem one_gain_two_branch_tests :
    rentalStockAmounts 4999 = some (80000,30000,53086,12376) ∧
    rentalStockAmounts 5000 = some (80000,30000,60986,12376) :=
  by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
