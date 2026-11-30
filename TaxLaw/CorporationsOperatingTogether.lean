import TaxLaw.InterstateStatutoryConstruction
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Sale groupSales)
open California.Enterprise (Factor singleSales)
open Elections (Member Businesses Consolidation)

/-- §25128.7 explicitly excepts a trade described by §25128(b).
    That cross-reference requires no actual payroll or property numbers
    to establish that this provision does not apply. -/
def useSingle (x : FormulaYear) : Option (Option Int) :=
   if x.year<2013 then some none
   else if !formulaReady x then none
   else if Multistate.method (revenues x.groupAmounts) x.year=.equalThree then some none
   else (singleSales x.income x.sales).map some

theorem exception_to_one_factor (x : FormulaYear) (v : Option Int) :
   useSingle x=some v ↔
     (x.year<2013 ∧ v=none) ∨
     (2013≤x.year ∧ formulaReady x ∧
      ((majorTrade x ∧ v=none) ∨
       (¬majorTrade x ∧ Multistate.validShare x.sales ∧ v=some (rounded x.income x.sales)))) := by
  by_cases old : x.year < 2013
  · simp [useSingle,old];grind
  · have later : ¬x.year≤2012 := by omega
    by_cases big : majorTrade x <;> cases ready : formulaReady x <;>
      simp [useSingle,old,ready,big,codeMethod,qualified_income_formula,later,Option.map_eq_some_iff,amount_at_ratio] <;> grind

/-- Both companies subject to California franchise tax. One ordinary
    trade with only unrelated-party sales of goods. Input receipts are
    net of exclusions. All locations and taxability determinations
    refer to the same pair. -/
structure GoodsTrade where
  profitBeforeStateTax : Int
  receipts : List (Nat × Shipment)
  dualLoss : Bool
  foreignUseException : Bool
  deriving Repr,ToJson,FromJson

def transactions (unit : Bool) (t : GoodsTrade) : List Sale :=
  t.receipts.map fun (n,s) => ⟨n,0,goods unit s,false⟩

def grossSales (t : GoodsTrade) := (t.receipts.map Prod.fst).sum

def sharePeriod (unit : Bool) (m other : GoodsTrade) : FormulaYear :=
  let s := groupSales (transactions unit m)
  let basis := if unit then s.total+(groupSales (transactions unit other)).total else s.total
  let aggregate := if unit then grossSales m+grossSales other else grossSales m
  let earning := if unit then m.profitBeforeStateTax+other.profitBeforeStateTax else m.profitBeforeStateTax
  ⟨2025,[⟨aggregate,.other,false,false⟩],true,true,⟨0,0⟩,⟨0,0⟩,⟨s.here,basis⟩,earning⟩

def toMember (a b : GoodsTrade) : Option Member := do
  let sole ← apportion (sharePeriod false a b)
  let joint ← apportion (sharePeriod true a b)
  return ⟨a.profitBeforeStateTax,sole.here,joint.here,.currentLiabilityDeductible,
          a.dualLoss,a.foreignUseException⟩

structure TwoTrades where
  parent : GoodsTrade
  subsidiary : GoodsTrade
  directStock : List ClassLot
  board : Board
  unitary : Bool
  electConsolidated : Bool
  returningSameParentMonth : Option Nat
  waiver : Bool
  domesticCTaxableThroughoutBothNoOtherItemsOrRequirements : Bool
  deriving Repr,ToJson,FromJson

def federalChain (x : TwoTrades) : Elections.Group :=
   ⟨sharesHeld x.directStock,[],true,x.returningSameParentMonth,x.waiver,true,x.electConsolidated⟩

def californiaDecision (x : TwoTrades) (controlsBoard : Bool) : ControlYear :=
   ⟨⟨2025,2,controlsBoard,false,false,false,false,x.unitary,false,false⟩,
      false,false,false,false,none,false⟩

def companies (x : TwoTrades) (control : Bool) (parent subsidiary : Member) : Businesses :=
    ⟨federalChain x,control,x.unitary,parent,subsidiary,false,true⟩

def modeValid (x : TwoTrades) :=
   x.domesticCTaxableThroughoutBothNoOtherItemsOrRequirements &&
   x.board.holder==.corporationIncludingSAndDeemed23038 &&
   (x.parent.receipts++x.subsidiary.receipts).all (·.2.sellerTaxableHere)

def preparePair (x : TwoTrades) : Option Businesses := do
   if !modeValid x then none else
   let _ ← dualTest x.directStock
   let board ← votingControl x.board
   let p ← toMember x.parent x.subsidiary
   let s ← toMember x.subsidiary x.parent
   some (companies x board p s)

def combinedLiability (x : TwoTrades) : Except String Consolidation :=
  match preparePair x with
  | none => .error "Resolve domestic group and unitary status, adjusted stock, sales destinations, ordinary profits, state deduction and member activity."
  | some p => Elections.filingPair p

def groupExample (convertible unitary purchaserTax : Bool) : TwoTrades :=
  let delivered := Shipment.mk true true false true true true
  let out := Shipment.mk false false false true false true
  ⟨⟨200000,[(500000,delivered),(150000,goodsOut purchaserTax),(100000,out)],false,false⟩,
   ⟨-80000,[(125000,delivered),(125000,out)],false,false⟩,
   twoClasses convertible,⟨.corporationIncludingSAndDeemed23038,10,8,0,true,false,false,false⟩,
      unitary,true,none,false,true⟩
end TaxLaw.CompanyGroupLaw
