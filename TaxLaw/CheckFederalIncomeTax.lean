import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalOwnerSale
import TaxLaw.CheckFederalParentIncome
import TaxLaw.CheckFederalDividendCredit
import TaxLaw.CheckFederalAnnualIndex

namespace TaxLaw.CheckFederalIncomeTax
open Lean StatutoryCheck

inductive Facts where
  | annual (q : CheckFederalPersonalRates.Annual)
  | directStockSale (q : CheckFederalOwnerSale.Facts)
  | child8615 (q : CheckFederalFamilyRate.Family)
  | parent8814 (q : CheckFederalParentIncome.Family)
  | foreignDividends1116 (q : CheckFederalDividendCredit.Facts)
  | indexIncrease (q : CheckFederalAnnualIndex.Facts)
  | nonresidentAmountOutside871and877
  deriving Repr, ToJson, FromJson

inductive Result where
  | annual (tax : CheckFederalPersonalRates.Assessment)
  | owner (tax : CheckFederalOwnerSale.Tax)
  | child (tax : CheckFederalFamilyRate.Tax)
  | parent (tax : CheckFederalParentIncome.Tax)
  | foreignDividendAdjustment (tax : CheckFederalDividendCredit.Result)
  | inflation (measurement : CheckFederalAnnualIndex.Result)
  deriving Repr, DecidableEq, ToJson

def answer {T : Type} (asResult : T → Result) : Outcome T → Outcome Result
  | .outside => .outside
  | .needs q => .needs q
  | .ordinary t => .ordinary (asResult t)
  | .special t => .special (asResult t)

def run : Facts → Outcome Result
  | .annual x => answer .annual (CheckFederalPersonalRates.run x)
  | .directStockSale x => answer .owner (CheckFederalOwnerSale.run x)
  | .child8615 x => answer .child (CheckFederalFamilyRate.run x)
  | .parent8814 x => answer .parent (CheckFederalParentIncome.run x)
  | .foreignDividends1116 x => answer .foreignDividendAdjustment (CheckFederalDividendCredit.run x)
  | .indexIncrease x => answer .inflation (CheckFederalAnnualIndex.run x)
  | .nonresidentAmountOutside871and877 => .outside

def law : Facts → Outcome Result → Prop
  | .annual x,y => ∃ a, CheckFederalPersonalRates.law x a ∧ y = answer .annual a
  | .directStockSale x,y => ∃ a, CheckFederalOwnerSale.law x a ∧ y = answer .owner a
  | .child8615 x,y => ∃ a, CheckFederalFamilyRate.law x a ∧ y = answer .child a
  | .parent8814 x,y => ∃ a, CheckFederalParentIncome.law x a ∧ y = answer .parent a
  | .foreignDividends1116 x,y => ∃ a, CheckFederalDividendCredit.law x a ∧ y = answer .foreignDividendAdjustment a
  | .indexIncrease x,y => ∃ a, CheckFederalAnnualIndex.law x a ∧ y = answer .inflation a
  | .nonresidentAmountOutside871and877,y => y = .outside

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  cases x <;> simp only [run,law,← CheckFederalPersonalRates.annual_due,
    ← CheckFederalOwnerSale.investor_due,← CheckFederalFamilyRate.child_due,
    ← CheckFederalParentIncome.parent_due,← CheckFederalDividendCredit.foreign_baskets,
    ← CheckFederalAnnualIndex.inflation_calculation,exists_eq_left'] <;> exact eq_comm

def rates := rule law run agrees (.directStockSale CheckFederalOwnerSale.investor)

end TaxLaw.CheckFederalIncomeTax
