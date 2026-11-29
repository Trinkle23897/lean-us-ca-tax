import TaxLaw.IssueAndProject
namespace TaxLaw.BondLaw
open Lean
inductive FundingCost where
 | debt | shortSaleBySeller | collateralUsedByAnother
 deriving DecidableEq,Repr,FromJson,ToJson
inductive Allocation where
 | nonInterestToExemptNonInterest | producingWhollyExemptInterest212
 | carryExemptBond (form : FundingCost) (cashCollateralNoMaterialEarnings : Bool)
 | carryShares (regulated managementOrSeries distributedToHolderYear : Bool)
 | other
 deriving DecidableEq,Repr,FromJson,ToJson
-- Each row covers only the amount otherwise deductible and
-- allocated to this class under the particular jurisdiction's law.
structure Cost where
 amount : Nat
 classOfCost : Allocation
 solelyMilitaryOrExemptParsonageAllowanceForHomeInterestOrTax : Bool
 deriving Repr,FromJson,ToJson
def barCost (ca : Bool) : Allocation → Bool
 | .nonInterestToExemptNonInterest | .producingWhollyExemptInterest212=>true
 | .carryExemptBond i cash=>i != .shortSaleBySeller || !cash
 | .carryShares r m p=>(if ca then m else r) && p
 | .other=>false
def deniedCost (ca : Bool) (x : Cost) :=
 if !x.solelyMilitaryOrExemptParsonageAllowanceForHomeInterestOrTax && barCost ca x.classOfCost
 then x.amount else 0
def CoveredExpense (ca : Bool) (k : Allocation) : Prop :=
 match k with
 | .carryExemptBond form cash=>form=.shortSaleBySeller → ¬cash
 | .carryShares r m p=> p ∧ ((¬ca ∧ r) ∨ (ca ∧ m))
 | .other=>False
 | _=>True
theorem expense_class (ca : Bool) (k : Allocation) : barCost ca k ↔ CoveredExpense ca k := by
 cases k <;> simp [barCost,CoveredExpense] <;> grind
theorem interest_class (ca : Bool) (x : Cost) (v : Nat) :
 some (deniedCost ca x)=some v ↔
 ((¬x.solelyMilitaryOrExemptParsonageAllowanceForHomeInterestOrTax ∧ CoveredExpense ca x.classOfCost ∧ v=x.amount) ∨
 ((x.solelyMilitaryOrExemptParsonageAllowanceForHomeInterestOrTax ∨ ¬CoveredExpense ca x.classOfCost) ∧ v=0)) := by
 have t:=expense_class ca x.classOfCost
 simp [deniedCost];grind
structure FundSlice where
 regulatedAndDistributedIncluding855 : Bool
 expense : Nat
 exemptIncome : Nat
 grossIncome : Nat
 gainNet1222 : Nat
 deriving Repr,FromJson,ToJson
-- Fraction of the otherwise deductible amount. Preserve its
-- exact numerator and denominator until actual reporting.
def fundCost (x : FundSlice) : Option (Nat × Nat) :=
 if !x.regulatedAndDistributedIncluding855 then some (0,1)
 else if x.gainNet1222>x.grossIncome || x.grossIncome+x.exemptIncome=x.gainNet1222 then none
 else some (x.expense*x.exemptIncome,x.exemptIncome+(x.grossIncome-x.gainNet1222))
theorem no_gain_in_denominator (x : FundSlice) (v : Nat × Nat) :
 fundCost x=some v ↔ if x.regulatedAndDistributedIncluding855 then
 v.2>0 ∧ v.2≥x.exemptIncome ∧ v.2+x.gainNet1222=x.exemptIncome+x.grossIncome ∧ v.1=x.expense*x.exemptIncome
 else v=(0,1) := by
 rcases v with ⟨a,b⟩;simp [fundCost];grind
def costAlloc (exempt : Bool) (amount : Nat) : Cost :=
 ⟨amount,if exempt then .carryExemptBond .debt false else .other,false⟩
theorem tracing_before_limit (ca exempt : Bool) (amount : Nat) :
 deniedCost ca (costAlloc exempt amount) = if exempt then amount else 0 := by
 cases exempt <;>rfl
end TaxLaw.BondLaw
