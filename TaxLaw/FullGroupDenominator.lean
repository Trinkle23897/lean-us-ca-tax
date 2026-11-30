import TaxLaw.NonbusinessByLocation
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Method Revenue qualified gross method denominator validShare weightedBy)
open California.Enterprise (Factor singleSales)

inductive ActivityType where
  | agriculture | commodityOnFarm (unmanufactured : Bool) (regularlyProduced totalTreated : Nat)
  | extraction | charteredSavings | substantialBankCompetition | other
  deriving DecidableEq,Repr,ToJson,FromJson

structure GroupReceipt where
  amount25120 : Nat
  activity : ActivityType
  withinCombinedTrade : Bool
  excludedFromSalesBy25137 : Bool
  deriving Repr,ToJson,FromJson

def category : ActivityType → Nat
  | .agriculture => 0
  | .commodityOnFarm u n t => if Multistate.farmProcessing true u n t then 0 else 3
  | .extraction => 1
  | .charteredSavings | .substantialBankCompetition => 2
  | .other => 3

def amountOf (k : Nat) (l : List GroupReceipt) :=
  (l.map fun r => if r.withinCombinedTrade || category r.activity != k then 0 else r.amount25120).sum

def revenues (l : List GroupReceipt) : Revenue := ⟨amountOf 0 l,amountOf 1 l,amountOf 2 l,amountOf 3 l⟩

def farmBounds : ActivityType → Bool
  | .commodityOnFarm _ a n => a≤n && n>0
  | _ => true

theorem commodity_test (u : Bool) (a n : Nat) :
    category (.commodityOnFarm u a n)=0 ↔ u ∧ n<2*a := by
  simp [category,Multistate.farmProcessing]

theorem sales_exception_not_in_receipt_test (x : GroupReceipt) (xs : List GroupReceipt) (b : Bool) :
    revenues ({x with excludedFromSalesBy25137:=b}::xs)=revenues (x::xs) := by
  simp [revenues,amountOf]

structure FormulaYear where
  year : Nat
  groupAmounts : List GroupReceipt
  distinctTradeSameDenominators : Bool
  pre2025QualifiedFinancialRuleInForce : Bool
  property : Factor
  payroll : Factor
  sales : Factor
  income : Int
  deriving Repr,ToJson,FromJson

def formulaReady (x : FormulaYear) :=
  x.distinctTradeSameDenominators && x.groupAmounts.all (fun e => farmBounds e.activity) &&
  gross (revenues x.groupAmounts)>0 &&
    (x.year≥2025 || (revenues x.groupAmounts).savingsOrFinancial==0 ||
       x.pre2025QualifiedFinancialRuleInForce)

def majorTrade (x : FormulaYear) :=
  let r := revenues x.groupAmounts
  if x.year<2025 then r.other<r.agriculture+r.extraction+r.savingsOrFinancial
  else r.other+r.savingsOrFinancial<r.agriculture+r.extraction
  deriving Decidable

def codeMethod (x : FormulaYear) : Method :=
  if majorTrade x then .equalThree else if x.year≤2012 then .doubleSales else .bySales

theorem qualified_income_formula (x : FormulaYear) :
  method (revenues x.groupAmounts) x.year=codeMethod x := by
  simp [method,qualified,gross,codeMethod,majorTrade];grind

structure Apportioned where
  methodUsed : Method
  exactRatio : Factor
  here : Int
  deriving Repr,ToJson,DecidableEq

/-- Either provision can select the appropriate cross-reference.
    Invalid or missing factors need regulatory resolution. -/
def apportion (x : FormulaYear) : Option Apportioned := do
  if !formulaReady x then none else
  let group := revenues x.groupAmounts
  let r ← denominator group x.year x.property x.payroll x.sales
  let amount ← singleSales x.income r
  some ⟨method group x.year,r,amount⟩

def selectedRatio (x : FormulaYear) : Method → Factor
   | .bySales => x.sales
   | .equalThree => weightedBy x.property x.payroll x.sales 1
   | .doubleSales => weightedBy x.property x.payroll x.sales 2

def factorsUsable (x : FormulaYear) (m : Method) :=
    validShare x.sales ∧ (m≠.bySales → validShare x.property ∧ validShare x.payroll)

theorem relevant_factors (x : FormulaYear) (f : Factor) :
   denominator (revenues x.groupAmounts) x.year x.property x.payroll x.sales=some f ↔
       factorsUsable x (codeMethod x) ∧ f=selectedRatio x (codeMethod x) := by
  cases h : codeMethod x <;>
    simp [denominator,qualified_income_formula,h,selectedRatio,factorsUsable] <;> grind

theorem three_or_sales (x : FormulaYear) (v : Apportioned) :
    apportion x=some v ↔ formulaReady x ∧ v.methodUsed=codeMethod x ∧
     factorsUsable x v.methodUsed ∧ v.exactRatio=selectedRatio x v.methodUsed ∧
     validShare v.exactRatio ∧ v.here=rounded x.income v.exactRatio := by
  cases v
  simp [apportion,Option.bind_eq_some_iff,relevant_factors,qualified_income_formula,amount_at_ratio];grind

def businessExample (farm year : Nat) : FormulaYear :=
  ⟨year,[⟨farm,.agriculture,false,true⟩,⟨1000000-farm,.other,false,false⟩,
    ⟨10000000,.other,true,false⟩],true,true,⟨40000,100000⟩,⟨70000,100000⟩,
      ⟨100000,1000000⟩,100000⟩

def bankYear (y : Nat) : FormulaYear :=
   {businessExample 0 y with groupAmounts:=[⟨1000000,.substantialBankCompetition,false,false⟩]}
end TaxLaw.CompanyGroupLaw
