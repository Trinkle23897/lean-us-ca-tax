import TaxLaw.DeductibleExpenses
import TaxLaw.GrossPostings
import TaxLaw.ItemizedLimits
import TaxLaw.Households

namespace TaxLaw.IncomeDeductionsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Each line is the part allocable to taxable income. Amounts for business,
    rents, royalties, asset basis and deductions above the line must be removed. -/
structure BillLine where
  expense : Expense
  personal : PrivateExpense
  barredByOtherPartIX : Bool
  deriving Repr, ToJson, FromJson

def miscellaneousCost (x : BillLine) :=
  if personalBar x.expense.individual x.personal || x.barredByOtherPartIX then 0
  else beforeOtherLimits x.expense

structure ExpenseReturn where
  owner : Personal.Input
  disjointAllocatedCostsSubjectOnlyToOrdinaryMiscRules : Bool
  lines : List BillLine
  deriving Repr, ToJson, FromJson

def newCosts (r : ExpenseReturn) := (r.lines.map miscellaneousCost).sum
def afterFloor (agi : Int) (cost : Nat) :=
  cost - (California.percent (California.pos agi) 2).toNat
def marginalCost (agi : Int) (prior added : Nat) :=
  afterFloor agi (prior + added) - afterFloor agi prior

theorem one_floor_per_return (agi : Int) (prior added : Nat) :
    marginalCost agi prior added ≤ added ∧
    afterFloor agi prior + marginalCost agi prior added =
      afterFloor agi (prior + added) := by
  unfold marginalCost afterFloor
  omega

theorem amounts_on_schedule_ca (agi : Int) (a : California.ItemInputs)
    (h : TaxCode.Individual.Household) (added : Nat) :
    let b := {a with miscSubjectToFloor := a.miscSubjectToFloor + added}
    (California.itemized h b agi).beforeLimit =
      (California.itemized h a agi).beforeLimit + marginalCost agi a.miscSubjectToFloor added ∧
    (California.itemized h b agi).forAMT = (California.itemized h a agi).forAMT := by
  refine ⟨?_,OrdinaryBase.amt_reversal _ _ _ _⟩
  simp only [California.itemized,marginalCost,afterFloor,California.percent,
    California.nearest,California.pos,Int.ofNat_eq_natCast]
  omega

structure ExpenseBill where
  newEligible : Nat
  federalMisc : Nat
  additionalStateBeforeOverallLimit : Nat
  federalAGI : Int
  caAGI : Int
  federalTax : Int
  stateTax : Int
  total : Int
  deriving Repr, ToJson, DecidableEq

def expenseTaxes (q : ExpenseReturn) : Option ExpenseBill := do
  if !q.disjointAllocatedCostsSubjectOnlyToOrdinaryMiscRules ||
     q.owner.base.california.residence.source?.isSome then none
  else
    let n := newCosts q
    let r ← (Personal.calculate (OrdinaryBase.post q.owner 0 0 0 n)).toOption
    let prior := q.owner.base.california.items.miscSubjectToFloor
    let agi := r.federal.line.agi
    let federal := OrdinaryBase.limitedFloor false agi n n
    return ⟨n,federal,marginalCost agi prior n,agi,r.california.worldAGI,
      r.federal.line.netTax,r.california.netTax,r.netTax⟩

def expenseTaxRule (k : String) (x : ExpenseReturn) : Option (Resolution ExpenseBill) :=
  if k == "US:212" || k == "US:262" || k == "17076" || k == "17201" then
    (expenseTaxes x).map fun a => .onlyWhen true a a
  else none
theorem expenseTax_cases (k : String) (x : ExpenseReturn) (v : ExpenseBill) :
    resolve (expenseTaxRule k) x = some v ↔ permits (expenseTaxRule k) x v :=
  prescribed_effect _ _ _

def preparationCosts (n : Nat) : Expense := ⟨true,true,true,true,false,false,false,true,n⟩

def investmentCosts (incomePurpose : Bool) : ExpenseReturn :=
  let x := Cases.baseline
  let a := x.base.california
  let b := {x.base with household := {x.base.household with mortgageInterest := 16000},
                        california := {a with items := {a.items with miscSubjectToFloor := 1500}}}
  let expense : Expense := ⟨true,true,true,true,false,true,incomePurpose,false,4500⟩
  ⟨{x with base := b},true,[⟨expense,⟨false,false,false,false⟩,false⟩]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem same_fee_two_returns :
    expenseTaxes (investmentCosts true) =
      some ⟨4500,0,4000,100000,100000,13400,3726,17126⟩ ∧
    expenseTaxes (investmentCosts false) =
      some ⟨0,0,0,100000,100000,13400,4098,17498⟩ := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
