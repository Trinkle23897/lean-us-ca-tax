import TaxLaw.OilAndMiningCosts
namespace TaxLaw.BondLaw
open Lean
structure Pollution where
 corporationWithin291 : Bool
 elected169OnCertifiedFacility : Bool
 amortizablePrior : Nat
 deriving Repr,FromJson,ToJson
-- Output in fifths of a basis unit, only for the presumptively
-- amortizable amount. Establish the §169 election first.
def eligible169 (x : Pollution) := x.corporationWithin291 && x.elected169OnCertifiedFacility
def pollutionSplit (x : Pollution) :=
 if eligible169 x then (4*x.amortizablePrior,x.amortizablePrior) else (5*x.amortizablePrior,0)
theorem basis_to_depreciation (x : Pollution) (v : Nat × Nat) :
 some (pollutionSplit x)=some v ↔
 v.1+v.2=5*x.amortizablePrior ∧
 (if x.corporationWithin291 ∧ x.elected169OnCertifiedFacility then 4*v.2=v.1 else v.2=0) := by
 rcases v with ⟨a,b⟩;simp [pollutionSplit,eligible169];grind
structure ExtraGain where
 corporationWithin291 : Bool
 disposed1250cDuringYear : Bool
 exceptionPart1250d : Bool
 certifiedPartWith169Election : Bool
 ordinaryOnHypothetical1245 : Nat
 ordinary1250Before291 : Nat
 reit856 : Bool
 capitalGainDividendTreatedPaidFromExcess : Nat
 portionToApplicableCorporations : Nat
 deriving Repr,FromJson,ToJson
def computedGain (x : ExtraGain) :=
 if !x.corporationWithin291 || !x.disposed1250cDuringYear || x.exceptionPart1250d || x.certifiedPartWith169Election
 then 0 else x.ordinaryOnHypothetical1245-x.ordinary1250Before291
def passGain (x : ExtraGain) : Option (Nat × Nat) :=
 let total:=computedGain x
 if !x.reit856 then some (total,0)
 else if x.capitalGainDividendTreatedPaidFromExcess>total ||
   x.portionToApplicableCorporations>x.capitalGainDividendTreatedPaidFromExcess then none
 else some (total-x.capitalGainDividendTreatedPaidFromExcess,x.portionToApplicableCorporations)
-- Recognize one fifth of the first component. The second
-- is gain retaining its character BEFORE the shareholder test.
theorem reit_passthrough (x : ExtraGain) (v : Nat × Nat) :
 passGain x=some v ↔
 let gross:=if x.corporationWithin291 ∧ x.disposed1250cDuringYear ∧ ¬x.certifiedPartWith169Election ∧ ¬x.exceptionPart1250d
      then x.ordinaryOnHypothetical1245-x.ordinary1250Before291 else 0
 if x.reit856 then v.1+x.capitalGainDividendTreatedPaidFromExcess=gross ∧
 v.2=x.portionToApplicableCorporations ∧ v.2≤x.capitalGainDividendTreatedPaidFromExcess
 else v.1=gross ∧ v.2=0 := by
 rcases v with ⟨a,b⟩;simp [passGain,computedGain];grind
end TaxLaw.BondLaw
