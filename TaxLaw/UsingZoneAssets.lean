import TaxLaw.BoundariesAndQuotas
namespace TaxLaw.StockExclusionLaw
open Lean
open California (Date)
structure Renovation where
 wouldDepreciateUnder168 : Bool
 substantiallyAllActiveUseInZone : Bool
 qualifiedPurchaseAfterDesignation : Bool
 originalUseStartsWithTaxpayer : Bool
 eligible24MonthIntervals : List (Nat × Nat)
 deriving Repr,ToJson,FromJson
def rebuilt (facility : Bool) (x : Nat × Nat) :=
 x.2>5000 && 100*x.2>(if facility then 15 else 100)*x.1
def propertyEligible (facility : Bool) (q : Renovation) :=
 q.wouldDepreciateUnder168 && q.substantiallyAllActiveUseInZone &&
 (q.qualifiedPurchaseAfterDesignation && q.originalUseStartsWithTaxpayer ||
     q.eligible24MonthIntervals.any (rebuilt facility))
theorem two_criteria_waived (f : Bool) (q : Renovation) (v : Bool) :
 some (propertyEligible f q)=some v ↔ (v=true ↔ q.wouldDepreciateUnder168 ∧
   q.substantiallyAllActiveUseInZone ∧ ((q.qualifiedPurchaseAfterDesignation ∧ q.originalUseStartsWithTaxpayer) ∨
   ∃ p∈q.eligible24MonthIntervals,100*p.2>max 500000 ((if f then 15 else 100)*p.1))) := by
 have h:∀ (p : Nat×Nat),rebuilt f p=true ↔ 100*p.2>max 500000 ((if f then 15 else 100)*p.1):=by
    intro p; simp [rebuilt];omega
 cases v <;>simp [propertyEligible,h,and_assoc] <;>grind
def newWalls : Renovation:=⟨true,true,false,false,[(120000,18001)]⟩

/-- Returns a floor on the placed-in-service date for the original-use test. -/
def leaseBack (q : Date × Date × Date) :=
 let a:=q.1
 let b:=q.2.1
 let c:=q.2.2
 if a.valid && b.valid && c.valid && (ISO.afterMonths a 3).valid && a.stamp≤b.stamp && b.stamp≤c.stamp
 then some (if ISO.within a 3 b then c else a) else none
theorem reset_floor (q : Date × Date × Date) (d : Date) :
 leaseBack q=some d ↔ q.1.valid ∧ q.2.1.valid ∧ q.2.2.valid ∧ (ISO.afterMonths q.1 3).valid ∧
   q.1.stamp≤q.2.1.stamp ∧ q.2.1.stamp≤q.2.2.stamp ∧
   d=if q.2.1.stamp≤(ISO.afterMonths q.1 3).stamp then q.2.2 else q.1 := by
 simp [leaseBack,ISO.within];grind

/-- Fiscal year of placement. Second output in half dollars.
    Third output refers to the recapture rule, not its amount. -/
def enhanced (x : Nat × Bool × Nat × Bool) :=
 let (y,b,c,ceases):=x
 let eligible:=b && y≤2020
 (if eligible then Elections.extra179 y c else (0,2*c),eligible&&ceases)
theorem year_cost_and_use (x : Nat × Bool × Nat × Bool) (v : (Nat × Nat) × Bool) :
 some (enhanced x)=some v ↔
   if x.1≤2020 ∧ x.2.1 then v.1.1=min 35000 x.2.2.1 ∧ v.1.2=x.2.2.1 ∧ v.2=x.2.2.2
   else v.1.1=0 ∧ v.1.2=2*x.2.2.1 ∧ v.2=false := by
 rcases x with ⟨y,b,c,d⟩;rcases v with ⟨⟨r,s⟩,t⟩
 by_cases k:y≤2020 <;>cases b <;>simp [enhanced,k,Elections.extra179] <;>grind

/-- The three express regulatory subjects in §1397F. -/
def address (x : Nat × Nat × Bool × Bool) :=
 if x.1=0 then none else some (decide (x.2.1≥x.1),x.2.2.1,x.2.2.2)
theorem combined_assistance (x : Nat × Nat × Bool × Bool) (v : Bool × Bool × Bool) :
 address x=some v ↔ 0<x.1 ∧ (v.1=true ↔ x.1≤x.2.1) ∧ v.2.1=x.2.2.1 ∧ v.2.2=x.2.2.2 := by
 rcases v with ⟨a,b,c⟩;simp [address];grind
end TaxLaw.StockExclusionLaw
