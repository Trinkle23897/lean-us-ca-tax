import TaxLaw.PredecessorActs
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (Affiliation)
deriving instance Repr,ToJson,FromJson for Affiliation
structure MarchBasis where
 acquired : California.Date
 priorAdjusted : Nat
 stock : Bool
 dueRegardToAssets : Bool
 marchFMV : Nat
 deriving Repr,ToJson,FromJson
def reliableValue (x : MarchBasis) :=
 x.acquired.valid && (x.acquired.stamp≥19130301 || !x.stock || x.dueRegardToAssets)
def gainOnly (x : MarchBasis) :=
 if reliableValue x then
   some (if x.acquired.stamp<19130301 then max x.priorAdjusted x.marchFMV else x.priorAdjusted)
 else none
theorem march_gain_only (x : MarchBasis) (n : Nat) :
 gainOnly x=some n ↔ reliableValue x ∧ n≥x.priorAdjusted ∧
     (n>x.priorAdjusted ↔ x.acquired.stamp<19130301 ∧ x.marchFMV>x.priorAdjusted) ∧
     (n>x.priorAdjusted → n=x.marchFMV) := by
 unfold gainOnly;grind

structure MortgageShare where
 issued303c : Bool
 initialHolder : Bool
 contribution : Nat
 expenses162d : Nat
 expenses24343d : Nat
 deriving Repr,ToJson,FromJson
def federalMortgage (ca : Bool) (x : MortgageShare) :=
 let e:=if ca then x.expenses24343d else x.expenses162d
 if x.issued303c && x.initialHolder && e≤x.contribution then some (x.contribution-e) else none
theorem enter_initial (ca : Bool) (x : MortgageShare) (n : Nat) :
 federalMortgage ca x=some n ↔ x.issued303c ∧ x.initialHolder ∧
    n+(if ca then x.expenses24343d else x.expenses162d)=x.contribution := by
 simp [federalMortgage];grind
structure AllBusiness where
 received : California.Date
 thenTaxable : Bool
 controlled24564 : Bool
 substantiallyAll : Bool
 gainOrLossRealized : Bool
 actuallyCounted : Bool
 transferorBasis : Nat
 deriving Repr,ToJson,FromJson
def previousOwner (x : AllBusiness) :=
 if x.received.valid && x.received.stamp>19280101 && x.thenTaxable && x.controlled24564 &&
       x.substantiallyAll && x.gainOrLossRealized && !x.actuallyCounted then some x.transferorBasis else none
theorem omitted_at_receipt (x : AllBusiness) (n : Nat) :
 previousOwner x=some n ↔ x.received.valid ∧ x.received.stamp>19280101 ∧ x.thenTaxable ∧
   x.controlled24564 ∧ x.substantiallyAll ∧ x.gainOrLossRealized ∧ ¬x.actuallyCounted ∧ n=x.transferorBasis := by
 simp [previousOwner];grind
def groupApproach (x : Affiliation) :=
 (x.acquiredFromAffiliateDuringAffiliation && x.heldAfterAffiliation,
   decide (x.year≥1929) && x.heldDuringCoveredConsolidation,
   decide (x.year≥1929) && x.acquiredDuringCoveredConsolidation)
theorem covered_period (q : Affiliation) (v : Bool × Bool × Bool) :
 some (groupApproach q)=some v ↔
   (v.1=true ↔ q.acquiredFromAffiliateDuringAffiliation ∧ q.heldAfterAffiliation) ∧
   (v.2.1=true ↔ q.heldDuringCoveredConsolidation ∧ q.year≥1929) ∧
   (v.2.2=true ↔ q.acquiredDuringCoveredConsolidation ∧ q.year≥1929) := by
 rcases v with ⟨a,b,c⟩;simp [groupApproach];grind
def oldValue (m : Nat) : MarchBasis := ⟨⟨1913,2,28⟩,13000,true,true,m⟩
end TaxLaw.ExchangeGainLaw
