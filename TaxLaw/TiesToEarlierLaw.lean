import TaxLaw.EffectiveDayAndYear
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Transition Retained PriorItem PriorLaw)
open California (Date)
deriving instance Repr,ToJson,FromJson for Transition,PriorItem,PriorLaw
deriving instance Repr,ToJson for Retained

def continued (sameMatterAndSubstantiallySame : Bool × Bool) :=
  provenIf (sameMatterAndSubstantiallySame.1 && sameMatterAndSubstantiallySame.2)
theorem restatement (x : Bool × Bool) (v : Bool) :
 continued x=some v ↔ x.1 ∧ x.2 ∧ v=true := by
  simp [continued,positive_only,and_assoc]
structure Repeal where
 item : PriorItem
 arose : Date
 repealed : Date
 occurredFirstSameDay : Option Bool
 deriving Repr,ToJson,FromJson
def antedates (q : Repeal) :=
  q.arose.stamp < q.repealed.stamp ||
   (q.arose.stamp == q.repealed.stamp && q.occurredFirstSameDay == some true)
def survives (q : Repeal) := provenIf (q.arose.valid && q.repealed.valid && antedates q)
theorem enforce_as_before (x : Repeal) (v : Bool) :
 survives x=some v ↔ x.arose.valid ∧ x.repealed.valid ∧ v=true ∧
  (x.arose.stamp<x.repealed.stamp ∨ (x.arose.stamp=x.repealed.stamp ∧ x.occurredFirstSameDay=some true)) := by
  simp [survives,positive_only,antedates];grind

/-- The relevant adjustment year is an income year before 1987
    for part 11, a taxable year otherwise. -/
theorem before_reform (corp : Bool) (q : Transition) (v : Retained) :
 Conform.preserved corp q=some v ↔
  (∃ term, q=.priorCreditLossOrExcessContribution true term ∧ v=.carry term) ∨
  (∃ ac year, q=.basis ac year ∧ ac<1987 ∧ v=.acquisitionBasis ac (year<1987)) ∨
  (corp ∧ q=.alternativeMinimumTax 1987 ∧ v=.taxOnPreferences) := by
  cases q <;> simp [Conform.preserved] <;> grind

def earlierReference (counterpart1954 : Bool) (q : PriorLaw) :=
 let ok := if counterpart1954 then !q.referenceAppliesToTime else
     q.refersOrDependsOnEarlierPeriod && q.appropriateConsistentWithPurpose
 if q.counterpartApplies && ok then some q.counterpart else none
theorem law_of_period (old : Bool) (q : PriorLaw) (v : String) :
 earlierReference old q=some v ↔ q.counterpartApplies ∧ v=q.counterpart ∧
     ((old ∧ ¬q.referenceAppliesToTime) ∨
      (¬old ∧ q.refersOrDependsOnEarlierPeriod ∧ q.appropriateConsistentWithPurpose)) := by
   cases old <;> simp [earlierReference] <;>grind
end TaxLaw.ConstructionLaw
