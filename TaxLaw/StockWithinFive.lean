import TaxLaw.EquipmentGroup
import TaxLaw.HoldingPurpose
namespace TaxLaw.BarrierLaw
open Lean
/- The (a)(4) "if and only if" condition changes with the
    cross-reference. Options, including chains, take priority.
    Under §465 do not attribute a partner's stock merely by that
    relationship. Family uses the same exhaustive list as §267. -/
open HeldCompany
deriving instance Repr,ToJson,FromJson for Origin
structure Concentration where
 source : Origin
 line : Related.Kin
 ownedByPartner : Bool
 optionOrChain : Bool
 makesPHCOr543Item : Bool
 makesOwnershipTest : Bool
 deriving Repr,FromJson,ToJson
def relationship544 (risk : Bool) (x : Concentration) :=
 let trace:=Related.family x.line || (!risk && x.ownedByPartner)
 acquiredAs (if risk then x.makesOwnershipTest else x.makesPHCOr543Item)
      (trace && attributableByRelationship x.source) x.optionOrChain
-- A negative answer is a finding of *no* such attribution;
-- it differs from missing facts about the source.
theorem through_option (risk : Bool) (x : Concentration) (v : Option Origin) :
 some (relationship544 risk x)=some v ↔
 (if (risk ∧ x.makesOwnershipTest) ∨ (¬risk ∧ x.makesPHCOr543Item) then
   if x.optionOrChain then v=some .optionRight
   else if (Related.family x.line ∨ (¬risk ∧ x.ownedByPartner)) ∧ x.source≠.familyOrPartner
        then v=some .familyOrPartner else v=none
 else v=none) := by
 simp [relationship544,acquiredAs,attributableByRelationship];grind
def partnerStock : Concentration := ⟨.actual,.collateralOrOther,true,false,true,true⟩

/-- One class per distinct conversion date, including future
    dates. Include every earlier class if using a later one.
    Test the adverse effect of the selected set externally. -/
structure Convertible where
 classes : List (Nat × Bool)
 forcesPHCOrSpecifiedIncome : Bool
 forcesOwnershipTest : Bool
 deriving Repr,ToJson,FromJson
def eligibleSeries (risk : Bool) (x : Convertible) :=
 (if risk then x.forcesOwnershipTest else x.forcesPHCOrSpecifiedIncome) &&
 x.classes.any Prod.snd && x.classes.all fun i=>
  x.classes.all fun j=> !i.2 || i.1<j.1 || j.2
theorem no_missing_earlier (r : Bool) (x : Convertible) (v : Bool) :
 some (eligibleSeries r x)=some v ↔
 (v=true ↔ (if r then x.forcesOwnershipTest else x.forcesPHCOrSpecifiedIncome) ∧
  (∃ i∈x.classes,i.2) ∧
  ∀ i∈x.classes, ∀ j∈x.classes, i.2 → j.1≤i.1 → j.2) := by
 rw [Option.some.injEq,Eq.comm,Bool.eq_iff_iff]
 simp only [eligibleSeries,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,Bool.or_eq_true,
   Bool.not_eq_true',decide_eq_true_eq]
 grind
def convertDates (earlier : Bool) : Convertible :=
 ⟨[(20260215,earlier),(20270501,true),(20270930,false)],false,true⟩
-- §542(a)(2) uses a simultaneous, attributed, nonoverlapping
-- stock value for AT MOST five statutory individuals. The amount
-- is not the sum of their individual peak holdings in the year.
structure Peak where
 dates : List (Nat × California.Enterprise.Factor)
 lastHalfCompleteAndNonoverlapping : Bool
 deriving Repr,ToJson,FromJson
def closeAtAnyTime (p : Peak) :=
 if p.lastHalfCompleteAndNonoverlapping && !p.dates.isEmpty &&
   p.dates.all (fun a=> a.1>0 && properPart a.2) then
    some (p.dates.any (fun a=> a.1≤5 && Related.majority a.2)) else none
theorem contemporaneous_stock (p : Peak) (v : Bool) :
 closeAtAnyTime p=some v ↔ p.lastHalfCompleteAndNonoverlapping ∧ p.dates≠[] ∧
   (∀ a∈p.dates,0<a.1 ∧ properPart a.2) ∧
   (v=true ↔ ∃ a∈p.dates,a.1≤5 ∧ 2*a.2.here>a.2.total) := by
 have eqb (b : Bool) : b=v ↔ (v=true ↔ b=true):=by cases b <;>cases v <;>decide
 simp only [closeAtAnyTime]
 simp [Related.majority,properPart];grind
def stockAt (owners : Nat) : Peak :=
 ⟨[(5,⟨5000,10000⟩),(owners,⟨5001,10000⟩)],true⟩
end TaxLaw.BarrierLaw
