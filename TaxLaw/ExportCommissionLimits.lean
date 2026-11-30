import TaxLaw.DomesticExportElection

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
inductive ExportPricingMethod where
  | receipts | sharedProfit | armLength | largest
  deriving Repr, ToJson, FromJson, DecidableEq
structure CommissionAnalysis where
  sale : DiscReceipt
  supplierUnder482 : Bool
  combinedTaxable : Nat
  separateDISCCost : Nat
  promotionalCostExFreightTax : Nat
  voluntaryDocumentedUSFreight : Nat
  overallThirdPartyProfitRatio : Option Markets.Fraction
  permittedIncome482 : Nat
  chosen : ExportPricingMethod
  groupingAllowancesAndMarketCostRulesVerified : Bool
  deriving Repr, ToJson, FromJson
def twicePromotion (x : CommissionAnalysis) :=
  2*x.promotionalCostExFreightTax + x.voluntaryDocumentedUSFreight
def grossReceiptMethod (x : CommissionAnalysis) :=
  let receipts := exportBase x.sale
  let general := DRD.ratio 1 100 (4*receipts+5*twicePromotion x)
  let other := (x.overallThirdPartyProfitRatio.map (International.weight receipts)).getD 0
  min general (max x.combinedTaxable other)
def sharedProfitMethod (x : CommissionAnalysis) :=
  min x.combinedTaxable (DRD.ratio 1 100 (50*x.combinedTaxable+5*twicePromotion x))
def allowedDiscProfit (x : CommissionAnalysis) : Option Nat := do
  guard (x.groupingAllowancesAndMarketCostRulesVerified && x.supplierUnder482 && eligibleReceipt x.sale &&
    (x.sale.kind == .goods || x.sale.kind == .rental) &&
    x.overallThirdPartyProfitRatio.all (fun q => q.valid && x.sale.kind == .goods) &&
    x.promotionalCostExFreightTax+x.voluntaryDocumentedUSFreight ≤ x.separateDISCCost)
  let gross := grossReceiptMethod x
  let half := sharedProfitMethod x
  let actual := x.permittedIncome482
  return match x.chosen with
   | .receipts => gross
   | .sharedProfit => half
   | .armLength => actual
   | .largest => max actual (max gross half)
def pricing994Rows (x : CommissionAnalysis) : List Finding :=
  let profit := allowedDiscProfit x
  let n := amountIf profit.isSome
  [optionalAmount profit ++ reviewIf profit.isNone "Establish qualified product, related supplier, grouping and allowable pricing.",
   n (grossReceiptMethod x),n (sharedProfitMethod x),n x.permittedIncome482,
   instructionIf profit.isSome "Apply the no-loss rule with any permitted third-party margin for sales.",
   amountIf (profit.isSome && x.sale.baseOfCommission.isSome) (profit.getD 0+x.separateDISCCost),
   n x.combinedTaxable,shareIf profit.isSome (twicePromotion x) 2]
def commissioningSale (wholeMargin : Bool) : CommissionAnalysis :=
  let r : DiscReceipt :=
    {kind := .goods,receiptsOrOtherGrossIncome := 6200,baseOfCommission := some 100000,
     product := some (manufacturedProduct 10)}
  ⟨r,true,1000,3000,1000,2000,if wholeMargin then some ⟨32,1000⟩ else none,900,.largest,true⟩
theorem commission_respects_product_cap :
    allowedDiscProfit (commissioningSale false) = some 1000 ∧
    allowedDiscProfit (commissioningSale true) = some 3200 ∧
    allowedDiscProfit {commissioningSale true with permittedIncome482 := 3600} = some 3600 := by decide +kernel
theorem supplier_profit_rule (x : CommissionAnalysis) (h : x.overallThirdPartyProfitRatio = none) :
    grossReceiptMethod x ≤ x.combinedTaxable ∧ sharedProfitMethod x ≤ x.combinedTaxable := by
  simp [grossReceiptMethod,sharedProfitMethod,h]
  exact ⟨Nat.min_le_right _ _,Nat.min_le_left _ _⟩
end TaxLaw.CorporateEarningsLaw
