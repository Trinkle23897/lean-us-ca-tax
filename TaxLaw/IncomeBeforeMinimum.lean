import TaxLaw.CaliforniaOptionLimit
namespace TaxLaw.FinancingLaw
open Lean
open Alt
def ownedInterest (x : IncomeShare) := (proportion x, receipts x)
theorem receipts_at_endpoint (x : IncomeShare) (v : Nat × Nat) :
 some (ownedInterest x)=some v ↔
 v.2=x.businessReceipts+x.nonbusinessReceipts-x.returnsAndAllowances ∧
 v.1=(if x.through=.direct then 10000 else if x.through=.joint then x.directBps
 else if x.closedOrDisposed then x.capitalBps else if x.entityReportsProfit then x.profitBps else x.lossBps) := by
 rcases v with ⟨a,b⟩
 unfold ownedInterest proportion choose
 cases x.through <;> simp [receipts] <;> grind
def removeBusiness (b : AllTrades) :=
 if valid b then some (change b) else none
theorem exact_receipts (x : AllTrades) (v : Int) :
 removeBusiness x=some v ↔ valid x ∧
 if weighted x<1000000000000 then v+max 0 x.taxableOwnerIncome=0 else v=x.stateBusinessAdjustment := by
 simp [removeBusiness,receipt_effect,Alt.qualifies];grind
-- Standard deduction claimed, §57(a)(5) federal amount and
-- §59(a) federal credit. Only the first changes the state base.
def nonconformityP (x : Nat × Nat × Nat) : Nat × Nat × Nat := (x.1,0,0)
theorem no_federal_carry_in (x v : Nat × Nat × Nat) :
 some (nonconformityP x)=some v ↔ v.1=x.1 ∧ v.2.1=0 ∧ v.2.2=0 := by
 rcases v with ⟨a,b,c⟩;simp [nonconformityP,eq_comm]
end TaxLaw.FinancingLaw
