import TaxLaw.QuarterClose
namespace TaxLaw.ProtectedLaw
open Lean
open Mutual
-- A single proportional group is either all reported amounts or
-- the post-December group. The rest have no allocated reduction.
def scaled (group reduction : Nat) (items : List Nat) :=
 (items.map (· * (group-reduction))).sum
theorem all_distributions (group reduction outside : Nat) (items : List Nat)
 (s : items.sum=group) (h : reduction≤group) :
 outside*group + scaled group reduction items + reduction*group =
    (outside+group)*group := by
 have factor (vs : List Nat) : scaled group reduction vs=vs.sum*(group-reduction) := by
   induction vs with
   | nil => simp [scaled]
   | cons x ls ih => simp only [scaled,List.map_cons,List.sum_cons,Nat.add_mul] at *;rw [ih]
 rw [factor,s,Nat.add_mul,Nat.mul_comm reduction,Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel h]

structure Portfolio where
 us : Declaration
 ca : Declaration
 received : Nat
 income : Personal.Input
 singleOtherwiseOrdinaryNoSpecialComponentsOrPriorInclusion : Bool
 deriving Repr,ToJson,FromJson
structure PortfolioTax where
 federal : Divided
 state : Divided
 taxes : Mutual.Result
 deriving Repr,ToJson
def portfolio2025 (x : Portfolio) : Except String PortfolioTax := do
 if x.us.yearStart != x.ca.yearStart || x.us.yearStart<20240101 || x.us.yearStart≥20260101 then
    throw "Verify matching taxable years and allocation of this receipt to the 2025 shareholder return."
 let some a:=singleDistribution x.us | throw "Unconfirmed federal RIC reporting."
 let some b:=singleDistribution x.ca | throw "Unconfirmed California RIC reporting."
 let r ← Mutual.payment ⟨x.income,x.singleOtherwiseOrdinaryNoSpecialComponentsOrPriorInclusion,x.received,x.us.items,x.ca.items⟩
 return ⟨a,b,r⟩

def BothDividends (x : Portfolio) (v : PortfolioTax) : Prop :=
 singleDistribution x.us=some v.federal ∧ singleDistribution x.ca=some v.state ∧
 v.taxes.federalExempt=v.federal.asReportedInWholeUnits ∧
 v.taxes.stateExempt=v.state.asReportedInWholeUnits ∧
 (v.taxes.adjustment+v.taxes.stateExempt:Int)=v.taxes.federalExempt ∧
 v.taxes.owner.netTax=v.taxes.owner.federal.line.netTax+v.taxes.owner.california.netTax

theorem reported_in_each (x : Portfolio) (v : PortfolioTax) (e : portfolio2025 x=.ok v) :
 BothDividends x v := by
 unfold portfolio2025 at e
 obtain ⟨_,e⟩:=acceptOnly e
 split at e <;> try contradiction
 rename_i u hu
 split at e <;> try contradiction
 rename_i b hb
 obtain ⟨t,r,e⟩:=ExclusionLaw.successfulStep e
 cases Except.ok.inj e
 unfold payment at r
 obtain ⟨_,r⟩:=acceptOnly r
 obtain ⟨_,r⟩:=acceptOnly r
 obtain ⟨ret,se,r⟩:=ExclusionLaw.successfulStep r
 cases Except.ok.inj r
 have a:=((pro_rata _ _).mp hu).2.1
 have c:=((pro_rata _ _).mp hb).2.1
 obtain ⟨w,_,rfl⟩:=Personal.selected_return _ _ se
 exact ⟨hu,hb,a.symm,c.symm,by dsimp;omega,Personal.net_balance _ w⟩
def afterDecember (reported : Nat) : Portfolio :=
 let b:=dividend 50000
 let letterFor:=Declaration.mk true false false false true false 20240701
 ⟨letterFor {b.us with reportedPostDecember:=some 20000,paidPostDecember:=true},
  letterFor {b.ca with fundIncomeExempt:=90000,reportedPostDecember:=some reported,paidPostDecember:=true},
  b.gross,b.income,true⟩
def fundAmounts (n : Nat) := (portfolio2025 (afterDecember n)).toOption.map fun v =>
 let t:=v.taxes.owner
 (v.taxes.federalExempt,v.taxes.stateExempt,t.federal.line.netTax,t.california.netTax,t.netTax)
end TaxLaw.ProtectedLaw
