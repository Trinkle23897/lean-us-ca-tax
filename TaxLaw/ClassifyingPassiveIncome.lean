import TaxLaw.HousingBeforeTheCredit
namespace TaxLaw.BarrierLaw
open Lean
open Passive
deriving instance Repr,FromJson,ToJson for IncomeType,Credit
-- Income, gains, deductions and losses associated with §280A(c)(5)
-- use are all outside §469. So are portfolio costs and gains subject
-- to (e)(1), working capital from those investments and earned income.
structure Posting where
 type : IncomeType
 ordinaryCourse : Bool
 investedWorkingCapital : Bool
 dwelling280Ac5 : Bool
 amount : Int
 dividendReduction243or245 : Nat
 includedInterestAndAllocationsConfirmed : Bool
 deriving Repr,ToJson,FromJson
def includedPassive (x : Posting) :=
 if !x.includedInterestAndAllocationsConfirmed || x.dividendReduction243or245>x.amount.toNat then none
 else some (if !x.dwelling280Ac5 && inPool x.type x.ordinaryCourse x.investedWorkingCapital
         then x.amount-x.dividendReduction243or245 else 0)
def Included (x : Posting) :=
 ¬x.dwelling280Ac5 ∧
  (x.type=.ordinary ∨ x.type=.dispositionOfPassiveInterest ∨
   ((x.type=.portfolioAndExpenses ∨ x.type=.investmentDisposition) ∧
      x.ordinaryCourse ∧ ¬x.investedWorkingCapital))
theorem separate_portfolio (x : Posting) (v : Int) :
 includedPassive x=some v ↔ x.includedInterestAndAllocationsConfirmed ∧
   x.dividendReduction243or245≤x.amount.toNat ∧
   (Included x → v+x.dividendReduction243or245=x.amount) ∧ (¬Included x → v=0):=by
 cases t:x.type <;>simp [includedPassive,t,Included,inPool] <;>grind
def portfolioItem : Posting:=⟨.portfolioAndExpenses,true,true,false,2000,500,true⟩
structure WorkingInterest where
 directOrUnlimited : Bool
 priorNonpassiveLossHereOrPredecessor : Bool
 thisYear : Int
 qualifyingCreditsOtherThan27 : Nat
 regularTaxOnNetIncome : Nat
 deriving Repr,ToJson,FromJson
-- Two statutory overrides. Other participation and allowance
-- tests are not decided by absence of either override.
def overridden (x : WorkingInterest) :=
 let once:=x.priorNonpassiveLossHereOrPredecessor
 (nonpassiveWorking x.directOrUnlimited once x.thisYear,
  laterOilCredit (once && x.thisYear>0) x.qualifyingCreditsOtherThan27 x.regularTaxOnNetIncome)
theorem prior_well_income (x : WorkingInterest) (v : Bool × Nat) :
 some (overridden x)=some v ↔
 (v.1=true ↔ x.directOrUnlimited ∨ (x.thisYear>0 ∧ x.priorNonpassiveLossHereOrPredecessor)) ∧
 v.2=(if x.priorNonpassiveLossHereOrPredecessor ∧ 0<x.thisYear
      then min x.regularTaxOnNetIncome x.qualifyingCreditsOtherThan27 else 0) := by
 rcases v with ⟨a,n⟩
 cases a <;>simp [overridden,nonpassiveWorking,laterOilCredit,Nat.min_comm] <;>grind
-- 469(c)(1),(5),(6) requires regulations for the two extra
-- classes. Do not include a §212 activity automatically.
structure Activity where
 trade : Bool
 research174 : Bool
 connectedOr212 : Bool
 regulationsInclude : Option Bool
 material : Bool
 deriving Repr,FromJson,ToJson
def nonRental (x : Activity) :=
 if x.material then some false
 else if x.trade || x.research174 then some true
 else if x.connectedOr212 then x.regulationsInclude else some false
theorem research_and_connection (x : Activity) (v : Bool) :
 nonRental x=some v ↔
 ((x.material ∧ ¬v) ∨ (¬x.material ∧
   (((x.trade ∨ x.research174) ∧ v) ∨ (¬x.trade ∧ ¬x.research174 ∧
    ((x.connectedOr212 ∧ x.regulationsInclude=some v) ∨ (¬x.connectedOr212 ∧ ¬v)))))) := by
 cases v <;>simp [nonRental] <;>grind
end TaxLaw.BarrierLaw
