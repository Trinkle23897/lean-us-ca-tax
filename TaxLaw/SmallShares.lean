import TaxLaw.ReserveConversion
import TaxLaw.OriginalStock
namespace TaxLaw.DamageLaw
open Lean
structure InvestorLoss where
 operatingSBICStock : Bool
 operatingSBICsStockFromConvertible304Debentures : Bool
 lossOtherwiseCapital : Bool
 loss : Nat
 deriving Repr,FromJson,ToJson
-- Second output is the express trade/business direction for §172.
-- No direction here leaves other NOL rules in force.
def fundLoss (debenture : Bool) (x : InvestorLoss) :=
 let applies:=x.lossOtherwiseCapital &&
    (if debenture then x.operatingSBICsStockFromConvertible304Debentures else x.operatingSBICStock)
 (if applies then x.loss else 0,applies && !debenture)
theorem fund_or_holder (debenture : Bool) (x : InvestorLoss) (v : Nat × Bool) :
 some (fundLoss debenture x)=some v ↔
 if ¬x.lossOtherwiseCapital then v=(0,false)
 else if debenture then v=(if x.operatingSBICsStockFromConvertible304Debentures then x.loss else 0,false)
 else if x.operatingSBICStock then v=(x.loss,true) else v=(0,false) := by
 cases debenture <;>simp [fundLoss] <;>grind
-- A post-1984 issue. Periods ending strictly before the loss,
-- newest first. Include predecessors in an F reorganization.
structure Books where
 operatingGrossReceipts : Nat
 royaltiesRentsDividendsInterestAnnuities : Nat
 gainsOnSecurities : Nat
 grossIncome : Nat
 deductionsWithout172243245 : Nat
 deriving Repr,FromJson,ToJson
structure Lookback where
 closedYearsBeforeLossNewestFirst : List Books
 unclosedFirstYearUpToLoss : Books
 essentiallyOperatingCompany : Bool
 deriving Repr,FromJson,ToJson
def tested (x : Lookback) :=
 match x.closedYearsBeforeLossNewestFirst with
 | []=>[x.unclosedFirstYearUpToLoss]
 | ys=>ys.take 5
def addYears (x : Lookback) (f : Books → Nat) := ((tested x).map f).sum
def exemption (x : Lookback) := decide (addYears x Books.grossIncome<addYears x Books.deductionsWithout172243245)
def passiveSum (x : Lookback) := addYears x Books.royaltiesRentsDividendsInterestAnnuities + addYears x Books.gainsOnSecurities
def carriedOn (x : Lookback) :=
 (exemption x,x.essentiallyOperatingCompany && (exemption x || addYears x Books.operatingGrossReceipts>passiveSum x))
theorem five_periods (x : Lookback) : 0<(tested x).length ∧ (tested x).length≤5 := by
 cases e:x.closedYearsBeforeLossNewestFirst <;>simp [tested,e] <;>omega
theorem receipts_or_deductions (x : Lookback) (v : Bool × Bool) :
 some (carriedOn x)=some v ↔
 (v.1 ↔ addYears x Books.deductionsWithout172243245>addYears x Books.grossIncome) ∧
 (v.2 ↔ x.essentiallyOperatingCompany ∧ (v.1 ∨ 2*addYears x Books.operatingGrossReceipts>
 addYears x Books.operatingGrossReceipts+passiveSum x)) := by
 rcases v with ⟨a,b⟩;simp [carriedOn,exemption];grind
def newCompany (deduct : Nat) : Lookback := ⟨[],⟨15000,10000,5000,30000,deduct⟩,true⟩
end TaxLaw.DamageLaw
