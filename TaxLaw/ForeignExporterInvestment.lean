import TaxLaw.ExportAssets
import TaxLaw.CompanyBusinessTests
import TaxLaw.DeathReporting

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
/-- The two statute tests use three-year gross receipts for eligibility
    but the year's net export income for the investment limit. -/
inductive ExportDeal where
  | saleOrAssociatedWork | propertyMakerIntangibleService | use | mixedService
  | interestFromTradeReceivable | outside
  deriving Repr, ToJson, FromJson, DecidableEq
structure ExportAmount where
  deal : ExportDeal
  customerUnrelated : Bool
  producedInUS : Bool
  destinationAbroad : Bool
  paragraphSpecificTests : Bool
  foreignBase : Bool
  netIncome : Nat
  receiptsOrCommissionBase : Nat
  comparablePart : Option Nat := none
  costOfProperty : Nat := 0
  totalCost : Nat := 0
  deriving Repr, ToJson, FromJson
def qualifying970 (x : ExportAmount) :=
  x.customerUnrelated && x.paragraphSpecificTests &&
  match x.deal with
  | .saleOrAssociatedWork | .propertyMakerIntangibleService => x.producedInUS && x.destinationAbroad
  | .use | .mixedService => x.producedInUS
  | .interestFromTradeReceivable => true
  | .outside => false
def exportNet (x : ExportAmount) :=
  if !qualifying970 x then 0
  else if x.deal != .mixedService then x.netIncome
  else x.comparablePart.getD (DRD.ratio x.costOfProperty x.totalCost x.netIncome)
inductive PromotionExpenseKind where
  | personnel | rental | depreciation | otherOrdinary
  deriving Repr, DecidableEq, ToJson, FromJson
structure ExportPromotion where
  category : PromotionExpenseKind
  foreign : Nat
  us : Nat
  allocableForeign : Nat
  allocableUS : Nat
  deriving Repr, ToJson, FromJson
def promotionAbroad (xs : List ExportPromotion) :=
  xs.all (fun p => 9*p.us ≤ p.foreign)
def promotionPart (xs : List ExportPromotion) (p : ExportPromotion) :=
  p.allocableForeign + if promotionAbroad xs then p.allocableUS else 0
inductive ForeignTradeAsset where
  | capital | exportInventory | handlingFacility | creditForPropertyOrService
  deriving Repr, DecidableEq, ToJson, FromJson
structure TradeAssetValue where
  kind : ForeignTradeAsset
  eligible : Bool
  basis : Nat
  liability : Nat
  deriving Repr, ToJson, FromJson
def tradeNet (p : TradeAssetValue) := if p.eligible then p.basis-p.liability else 0
structure ForeignExportTrade where
  cfc : Bool
  qualifiedBeforeOctober311971 : Bool
  longestLapse : Nat
  grossThree : Nat
  grossForeign : Nat
  grossExports : Nat
  grossUSAgriculture : Nat
  income : List ExportAmount
  expenses : List ExportPromotion
  prior : List TradeAssetValue
  closing : List TradeAssetValue
  netAssetLoss : Nat
  yearEnd : Date
  day75Election : Bool := false
  facilitiesDelayThrough : Option Date := none
  activityCategoriesNonnegativeAllocationsAndElectionsVerified : Bool
  deriving Repr, ToJson, FromJson
def oldTradeCompany (x : ForeignExportTrade) : Overseas.ExportTrade :=
  ⟨x.cfc,x.qualifiedBeforeOctober311971,x.longestLapse,x.grossThree,x.grossForeign,x.grossExports,x.grossUSAgriculture⟩
def tradeValid (x : ForeignExportTrade) :=
  x.activityCategoriesNonnegativeAllocationsAndElectionsVerified && x.yearEnd.valid2025 &&
  x.grossForeign ≤ x.grossThree && x.grossUSAgriculture ≤ x.grossExports && x.grossExports ≤ x.grossThree &&
  (x.expenses.map (·.category)).eraseDups.length == x.expenses.length &&
  x.expenses.all (fun p => p.allocableForeign ≤ p.foreign && p.allocableUS ≤ p.us) &&
  (x.facilitiesDelayThrough.isNone || x.facilitiesDelayThrough.any (fun d =>
    d.valid && d.stamp ≥ (Procedure.months x.yearEnd 12).stamp)) &&
  x.income.all (fun a => a.deal != .mixedService ||
    match a.comparablePart with
    | some v => v ≤ a.netIncome
    | none => a.totalCost > 0 && a.costOfProperty ≤ a.totalCost)
def taxableTrades (x : ForeignExportTrade) := x.income.filter (fun a => a.foreignBase && qualifying970 a)
def computedTradeCut (x : ForeignExportTrade) : Option Nat := do
  guard (tradeValid x)
  if !Overseas.oldEligible (oldTradeCompany x) then return 0
  let f := taxableTrades x
  return Overseas.permittedCut (f.map exportNet).sum (x.income.map exportNet).sum
    (x.expenses.map (promotionPart x.expenses)).sum (f.map (·.receiptsOrCommissionBase)).sum
    (x.prior.map tradeNet).sum (x.closing.map tradeNet).sum
def promotionAndGrowth (x : ForeignExportTrade) : List Finding :=
  let r := computedTradeCut x
  let ok := r.isSome && Overseas.oldEligible (oldTradeCompany x)
  let n := amountIf ok
  let a := (x.prior.map tradeNet).sum
  let b := (x.closing.map tradeNet).sum
  let f := taxableTrades x
  let close := if x.day75Election then Succession.plusDays x.yearEnd 75 else x.yearEnd
  [optionalAmount r ++ reviewIf r.isNone "Check activity allocations, costs and valuation elections.",
   shareIf ok (3*(x.expenses.map (promotionPart x.expenses)).sum) 2,
   shareIf ok (f.map (·.receiptsOrCommissionBase)).sum 10,
   n (f.map exportNet).sum,shareIf ok ((f.map exportNet).sum*(b-a)) (x.income.map exportNet).sum,
   instructionIf ok "The former withdrawal rule was repealed.",n b,n (b-a),n b,n a,
   n (a-x.netAssetLoss-b),n (a-x.netAssetLoss),n b,
   dateIf ok close ++ dateIf ok (x.facilitiesDelayThrough.getD close) ++
     instructionIf (ok && (x.day75Election || x.facilitiesDelayThrough.isSome)) "Carry elections forward until consent to revoke."]
def oldTradeFindings (x : ForeignExportTrade) : List Finding :=
  let ok := tradeValid x
  let n := amountIf ok
  let byDeal := fun k => ((x.income.filter (·.deal == k)).map exportNet).sum
  let asset := fun k => n ((x.closing.filter (·.kind == k)).map tradeNet).sum
  let expense := fun k => n ((x.expenses.filter (·.category == k)).map (promotionPart x.expenses)).sum
  [instructionIf (ok && Overseas.oldEligible (oldTradeCompany x)) "Qualified foreign export trade company." ++
     reviewIf (!ok) "Reconcile three-year income, property, relatedness and expense categories.",
   instructionIf x.cfc "Controlled foreign corporation.",
   ratioIf ok x.grossForeign x.grossThree,ratioIf ok x.grossExports x.grossThree,
   ratioIf ok x.grossUSAgriculture x.grossThree,
   instructionIf (!x.qualifiedBeforeOctober311971 || x.longestLapse ≥ 3) "Permanently outside the grandfather rule.",
   n (x.income.map exportNet).sum,n (byDeal .saleOrAssociatedWork),n (byDeal .propertyMakerIntangibleService),
   n (byDeal .use+byDeal .mixedService),n (byDeal .interestFromTradeReceivable),n (byDeal .mixedService),
   n (x.closing.map tradeNet).sum,asset .capital,asset .exportInventory,asset .handlingFacility,asset .creditForPropertyOrService,
   n (x.expenses.map (promotionPart x.expenses)).sum,expense .personnel,expense .rental,
   expense .depreciation,expense .otherOrdinary,
   amountIf (ok && !promotionAbroad x.expenses) 0,
   countIf ok (x.income.filter (·.producedInUS)).length,countIf ok (x.income.filter (·.customerUnrelated)).length]
def overseasMachinery (usPayroll : Nat) : ForeignExportTrade :=
  ⟨true,true,2,900000,810000,600000,450000,
   [⟨.saleOrAssociatedWork,true,true,true,true,true,20000,80000,none,0,0⟩,
    ⟨.mixedService,true,true,true,true,false,30000,60000,none,4000,12000⟩],
   [⟨.personnel,900,usPayroll,900,usPayroll⟩,⟨.rental,1800,200,1800,200⟩],
   [⟨.exportInventory,true,50000,10000⟩],[⟨.exportInventory,true,75000,10000⟩],
   0,⟨2025,12,31⟩,true,none,true⟩
theorem each_category_and_third_lapse :
    computedTradeCut (overseasMachinery 100) = some 4500 ∧
    computedTradeCut (overseasMachinery 101) = some 4050 ∧
    computedTradeCut {overseasMachinery 100 with longestLapse := 3} = some 0 ∧
    computedTradeCut {overseasMachinery 100 with closing := [⟨.exportInventory,true,54000,11000⟩]} = some 2000 :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
