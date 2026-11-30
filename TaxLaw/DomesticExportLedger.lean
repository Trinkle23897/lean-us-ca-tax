import TaxLaw.ExportPropertyAndAffiliates

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Markets (Fraction)
inductive ExportReceiptClass where
  | goods | rental | subsidiaryServices | otherAsset | affiliateDistribution | interest
  | engineeringConstruction | managerial | other
  deriving Repr, ToJson, FromJson, DecidableEq
inductive ProhibitedSale where
  | usUse | subsidy | requiredGovernmentPurchase | anotherGroupDISC | none
  deriving Repr, ToJson, FromJson, DecidableEq
structure DiscReceipt where
  kind : ExportReceiptClass
  receiptsOrOtherGrossIncome : Nat
  baseOfCommission : Option Nat := none
  statutoryCategoryFacts : Bool := true
  product : Option MadeForExport := none
  affiliate : Option ExportAffiliate := none
  excluded : ProhibitedSale := .none
  deriving Repr, ToJson, FromJson
def exportBase (x : DiscReceipt) := x.baseOfCommission.getD x.receiptsOrOtherGrossIncome
def eligibleReceipt (x : DiscReceipt) :=
  x.statutoryCategoryFacts && x.excluded == .none &&
  match x.kind with
  | .goods | .rental | .subsidiaryServices => x.product.any discProperty
  | .affiliateDistribution => x.affiliate.any affiliateStatus
  | .other => false
  | _ => true
inductive ExportAssetClass where
  | property | facility | receivable | workingCapital | producer | foreignStock
  | eximFCIA | exportLender | domesticDeposit | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure DiscAsset where
  kind : ExportAssetClass
  basis : Nat
  fairValue : Nat
  termsAndUse : Bool := true
  product : Option MadeForExport := none
  affiliate : Option ExportAffiliate := none
  loan : Option ProducerLoan := none
  deriving Repr, ToJson, FromJson
def eligibleAssetFraction (a : DiscAsset) : Fraction :=
  if !a.termsAndUse then ⟨0,1⟩ else
  match a.kind with
  | .property => ⟨if a.product.any discProperty then 1 else 0,1⟩
  | .foreignStock => ⟨if a.affiliate.any affiliateStatus then 1 else 0,1⟩
  | .producer => (a.loan.map (fun p => ⟨qualifyingLoan p,p.principal⟩)).getD ⟨0,1⟩
  | .other => ⟨0,1⟩
  | _ => ⟨1,1⟩
def exportBasis (a : DiscAsset) := International.weight a.basis (eligibleAssetFraction a)
def nonexportValue (a : DiscAsset) := a.fairValue - International.weight a.fairValue (eligibleAssetFraction a)
structure ExportTests where
  receipts : List DiscReceipt
  assets : List DiscAsset
  valuationClassificationControlledGroupAndAllocationsConfirmed : Bool
  deriving Repr, ToJson, FromJson
def receipts993 (x : ExportTests) : Fraction :=
  ⟨((x.receipts.filter eligibleReceipt).map exportBase).sum,(x.receipts.map exportBase).sum⟩
def assets993 (x : ExportTests) : Fraction :=
  ⟨(x.assets.map exportBasis).sum,(x.assets.map (·.basis)).sum⟩
def exportTestsReady (x : ExportTests) :=
  x.valuationClassificationControlledGroupAndAllocationsConfirmed &&
  (receipts993 x).valid && (assets993 x).valid &&
  x.receipts.all (fun r => r.baseOfCommission.all (fun n =>
    (r.kind matches .goods | .rental) && r.receiptsOrOtherGrossIncome ≤ n)) &&
  x.assets.all (fun a => (eligibleAssetFraction a).valid && a.loan.all (fun p =>
    producerTerms p && p.principal == a.basis && a.kind == .producer))
def namedReceiptsAndAssets (x : ExportTests) : List Finding :=
  let ok := exportTestsReady x
  let r := x.receipts
  let use := fun k => amountIf ok ((r.filter (fun s => eligibleReceipt s && s.kind == k)).map exportBase).sum
  let excluded := fun k => amountIf ok ((r.filter (·.excluded == k)).map exportBase).sum
  let asset := fun k => amountIf ok ((x.assets.filter (·.kind == k)).map exportBasis).sum
  [amountIf ok (receipts993 x).owned ++ reviewIf (!ok) "Verify categories, related parties, export use, asset bases and valuations.",
   use .goods,use .rental,use .subsidiaryServices,use .otherAsset,use .affiliateDistribution,
   use .interest,use .engineeringConstruction,use .managerial,
   amountIf ok ((r.filter (·.excluded != .none)).map exportBase).sum,
   excluded .usUse,excluded .subsidy,excluded .requiredGovernmentPurchase,excluded .anotherGroupDISC,
   instructionIf ok "Modified §1563(a) group uses more than half. Disregard subsection (b).",
   amountIf ok (assets993 x).owned,asset .property,asset .facility,asset .receivable,asset .workingCapital,
   asset .producer,asset .foreignStock,asset .eximFCIA,asset .exportLender,asset .domesticDeposit]
def export993Rows (x : ExportTests) : List Finding :=
  let product := ((x.receipts.filterMap (·.product)) ++ (x.assets.filterMap (·.product))).head?
  let subsidiary := ((x.receipts.filterMap (·.affiliate)) ++ (x.assets.filterMap (·.affiliate))).head?
  let loan := (x.assets.filterMap (·.loan)).head?
  namedReceiptsAndAssets x ++ exportPropertyRows (product.getD (manufacturedProduct 0)) product.isSome ++
  loanExportRows (loan.getD (plantExpansion 2030)) loan.isSome ++
  affiliatedExportRows (subsidiary.getD (relatedExportOffice 51)) subsidiary.isSome ++
  [amountIf (exportTestsReady x) (receipts993 x).total,instructionIf true "U.S. territory includes Puerto Rico and possessions."]
def commissionAssets (q : Nat) : ExportTests :=
  let r : DiscReceipt := {kind := .goods,receiptsOrOtherGrossIncome := 40000,baseOfCommission := some 950000,
                           product := some (manufacturedProduct 100)}
  let a : DiscAsset := {kind := .producer,basis := 40000,fairValue := 40000,loan := some (plantExpansion 2030)}
  ⟨[r,{kind := .other,receiptsOrOtherGrossIncome := 50000}],
   [a,{kind := .foreignStock,basis := q,fairValue := q,affiliate := some (relatedExportOffice 51)}],true⟩
theorem underlying_sales_and_partial_loan :
    sufficient95 (receipts993 (commissionAssets 259999)) ∧
    !sufficient95 (assets993 (commissionAssets 259999)) ∧
    sufficient95 (assets993 (commissionAssets 260000)) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
