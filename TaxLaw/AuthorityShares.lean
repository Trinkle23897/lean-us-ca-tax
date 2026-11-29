import TaxLaw.ResidentEstimates
namespace TaxLaw.BondLaw
open Lean
inductive Agency where
 | stateTogether | localAfterSurrender | constitutionalHomeRule
 deriving DecidableEq,Repr,FromJson,ToJson
structure IssuerPopulation where
 agency : Agency
 whole : Nat
 jurisdiction : Nat
 stateCeiling : Nat
 constitutionalCitiesTotal : Nat
 deriving Repr,FromJson,ToJson
-- Default method in dollars before purpose carryovers and
-- statutory reductions. Keep the exact ratio. Scholarship
-- funding issues use the responsible State or local agency.
def share (x : IssuerPopulation) : Nat × Nat :=
 let c:=x.stateCeiling-x.constitutionalCitiesTotal
 match x.agency with
 | .stateTogether=>(c,2)
 | .constitutionalHomeRule=>(x.stateCeiling*x.jurisdiction,x.whole)
 | .localAfterSurrender=>(c*x.jurisdiction,2*x.whole)
def issuerShare (x : IssuerPopulation) :=
 if x.jurisdiction>x.whole || x.whole=0 || x.constitutionalCitiesTotal>x.stateCeiling then none else some (share x)
theorem default_distribution (x : IssuerPopulation) (v : Nat × Nat) :
 issuerShare x=some v ↔
 x.whole>0 ∧ x.jurisdiction≤x.whole ∧ x.constitutionalCitiesTotal≤x.stateCeiling ∧
 (if x.agency=.constitutionalHomeRule then v=(x.stateCeiling*x.jurisdiction,x.whole)
 else if x.agency=.stateTogether then v=(x.stateCeiling-x.constitutionalCitiesTotal,2)
 else v=((x.stateCeiling-x.constitutionalCitiesTotal)*x.jurisdiction,2*x.whole)) := by
 cases k:x.agency <;> simp [issuerShare,share,k] <;>grind
structure Alternate where
 issued : Nat
 homeRuleFirstDayUnderConstitutionAdopted1970EffectiveJuly1971 : Bool
 cityConsentsOrProperHomeRuleLawChange : Bool
 stateLawEffective? : Option Nat
 gubernatorialProclamation : Bool
 endOfFirstRegularSessionYearAfter1986 : Nat
 deriving Repr,FromJson,ToJson
def canOverride (x : Alternate) :=
 let openToChange:= !x.homeRuleFirstDayUnderConstitutionAdopted1970EffectiveJuly1971 ||
       x.cityConsentsOrProperHomeRuleLawChange
 (openToChange && x.stateLawEffective?.any (· ≤ x.issued),
  openToChange && x.gubernatorialProclamation && x.issued≤x.endOfFirstRegularSessionYearAfter1986 &&
  x.stateLawEffective?.all (x.issued ≤ ·))
theorem no_unilateral_change (x : Alternate) (v : Bool × Bool) :
 some (canOverride x)=some v ↔
 if x.homeRuleFirstDayUnderConstitutionAdopted1970EffectiveJuly1971 ∧ ¬x.cityConsentsOrProperHomeRuleLawChange
 then v=(false,false) else
 (v.1 ↔ ∃ d,x.stateLawEffective?=some d ∧ d≤x.issued) ∧
 (v.2 ↔ x.gubernatorialProclamation ∧ x.issued≤x.endOfFirstRegularSessionYearAfter1986 ∧
   (∀ d,x.stateLawEffective?=some d → x.issued≤d)) := by
 rcases v with ⟨a,b⟩;unfold canOverride
 cases x.stateLawEffective? <;>simp [ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b] <;>grind
def overlap (x : Nat × Nat × Bool) :=
 if x.1<x.2.1 || (!x.2.2 && x.2.1>0) then none else some (x.1-x.2.1,x.2.1)
theorem surrender_to_next_smallest (x : Nat × Nat × Bool) (v : Nat × Nat) :
 overlap x=some v ↔ v.1+v.2=x.1 ∧ v.2=x.2.1 ∧ (v.2>0 → x.2.2) := by
 rcases v with ⟨a,b⟩;simp [overlap];grind
end TaxLaw.BondLaw
