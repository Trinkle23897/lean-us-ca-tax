import TaxLaw.ExporterIncome
import TaxLaw.ExportCommissionLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure ExportInvestments where
  foreign1231Cost : Nat := 0
  costQualifiedExportAssets : Nat := 0
  depreciationNonexport : Nat := 0
  foreignOutsiderFinance : Nat := 0
  foreignGroupEarnings : Nat := 0
  royaltiesDomestic : Nat := 0
  capitalFromDomestic : Nat := 0
  outstandingForeignGroupPaper : Nat := 0
  transfersToForeignBranches : Nat := 0
  qualifyingPre1972Borrowing : Nat := 0
  correspondingNetInvestment : Nat := 0
  nonoverlapLiquidOctober1971 : Nat := 0
  workingCapitalAtThatTime : Nat := 0
  outstandingGroupProducerLoans : Nat := 0
  alreadyDistributedDividends : Nat := 0
  deriving Repr, ToJson, FromJson
def transitionalExportFunds (x : ExportInvestments) :=
  (x.qualifyingPre1972Borrowing-x.correspondingNetInvestment) +
    (x.nonoverlapLiquidOctober1971-x.workingCapitalAtThatTime)
def twiceReductionsForeign (x : ExportInvestments) :=
  2*(x.foreignOutsiderFinance+x.depreciationNonexport+transitionalExportFunds x) +
    x.foreignGroupEarnings+x.royaltiesDomestic
def twiceGrowthForeign (x : ExportInvestments) :=
  2*(x.foreign1231Cost-x.costQualifiedExportAssets)-twiceReductionsForeign x
def twiceFundingForeign (x : ExportInvestments) :=
  2*(x.capitalFromDomestic+x.outstandingForeignGroupPaper+x.transfersToForeignBranches)+x.foreignGroupEarnings
def foreignOnProducerLoans (x : ExportInvestments) :=
  let amount := min (twiceGrowthForeign x) (min (twiceFundingForeign x) (2*x.outstandingGroupProducerLoans))
  DRD.ratio 1 2 (amount-2*x.alreadyDistributedDividends)
def investment995Rows (x : ExportInvestments) (ok : Bool) : List Finding :=
  let half := fun n => shareIf ok n 2
  let n := amountIf ok
  let e := half x.foreignGroupEarnings
  let g := half (twiceGrowthForeign x)
  let f := half (twiceFundingForeign x)
  let transitional := n (transitionalExportFunds x)
  [instructionIf ok "Use controlled-group cumulative amounts.",n (foreignOnProducerLoans x),g,f,n x.outstandingGroupProducerLoans,
   g,n (x.foreign1231Cost-x.costQualifiedExportAssets),half (twiceReductionsForeign x),n x.depreciationNonexport,
   n x.foreignOutsiderFinance,e,half x.royaltiesDomestic,transitional,n x.costQualifiedExportAssets,
   f,n x.capitalFromDomestic,n x.outstandingForeignGroupPaper,n x.transfersToForeignBranches,e,
   instructionIf ok "Separate domestic and foreign corporations in the §993(a)(3) group.",
   transitional,n (x.qualifyingPre1972Borrowing-x.correspondingNetInvestment),
   n x.qualifyingPre1972Borrowing,n x.correspondingNetInvestment,
   n (x.nonoverlapLiquidOctober1971-x.workingCapitalAtThatTime),
   n x.nonoverlapLiquidOctober1971,n x.alreadyDistributedDividends]
structure AccruedTransferGain where
  nowRecognized : Nat
  untaxedAtTransfer : Nat
  qualifiedExportAsset : Bool
  ordinaryToTransferor : Nat
  inventoryNow : Bool
  deriving Repr, ToJson, FromJson
def ordinaryNonexportGain (x : AccruedTransferGain) :=
  if x.qualifiedExportAsset then 0 else min x.nowRecognized x.untaxedAtTransfer
def otherInheritedGain (x : AccruedTransferGain) :=
  if x.qualifiedExportAsset && !x.inventoryNow then
    min x.nowRecognized (min x.untaxedAtTransfer x.ordinaryToTransferor) else 0
structure DISCComponents where
  gains : List AccruedTransferGain := []
  producerInterest : Nat := 0
  militaryPropertyGross : Nat := 0
  militaryCost : Nat := 0
  exportReceipts : Nat
  assignedAnnualCeiling : Nat := 10000000
  days : Nat := 365
  netIncomeOfSelectedExcess : Nat := 0
  taxable : Nat
  boycott : Markets.Fraction := ⟨0,1⟩
  governmentPaymentsBarred : Nat := 0
  investments : ExportInvestments := {}
  deriving Repr, ToJson, FromJson
def exportAnnualRoom (s : DISCComponents) := DRD.ratio s.days 365 s.assignedAnnualCeiling
def exportComponentsValid (s : DISCComponents) :=
  0 < s.days && s.days ≤ 365 && s.assignedAnnualCeiling ≤ 10000000 && s.boycott.valid &&
    s.netIncomeOfSelectedExcess ≤ s.exportReceipts-exportAnnualRoom s &&
    s.investments.costQualifiedExportAssets ≤ s.investments.foreign1231Cost
def determineDISCIncome (s : DISCComponents) (ep : Nat) (corporation : Bool) : Overseas.DiscIncome :=
  ⟨s.producerInterest,(s.gains.map ordinaryNonexportGain).sum+(s.gains.map otherInheritedGain).sum,
    s.militaryPropertyGross-s.militaryCost,s.netIncomeOfSelectedExcess,s.taxable,s.boycott,
    s.governmentPaymentsBarred,corporation,ep⟩
def balanceAfterItems (s : Overseas.DiscIncome) :=
  s.taxableBeforeDistributions-(s.loansInterest+s.prescribedCarryGains+DRD.ratio 1 2 s.militaryIncome+s.allocatedAboveTenMillion)
def fundedExporter : ExportInvestments :=
  {foreign1231Cost := 100000,costQualifiedExportAssets := 10000,depreciationNonexport := 30000,
   foreignGroupEarnings := 20000,capitalFromDomestic := 30000,
   outstandingGroupProducerLoans := 25000,alreadyDistributedDividends := 9000}
theorem cumulative_before_loan_limit :
    foreignOnProducerLoans fundedExporter = 16000 ∧
    foreignOnProducerLoans {fundedExporter with outstandingGroupProducerLoans := 50000} = 31000 ∧
    foreignOnProducerLoans {fundedExporter with alreadyDistributedDividends := 25000} = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
