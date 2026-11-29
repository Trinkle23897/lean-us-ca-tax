import TaxLaw.ProtectingNaturalHeritage
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Capped)
structure OneCarry where
  gift : Habitat
  usedOrRemovedEarlier : Nat
  earlierEligibilityUnusedBalanceNoFederalCarryOrOtherClaimsVerified : Bool
  electWholePoolOnTimely3870 : Bool
  deriving Repr,ToJson,FromJson
def available25 (company : Bool) (q : OneCarry) : Option Nat := do
 let a ← exclusive company q.gift
 if !q.earlierEligibilityUnusedBalanceNoFederalCarryOrOtherClaimsVerified ||
   q.gift.given.year < 2015 || q.gift.given.year ≥ 2025 ||
   q.usedOrRemovedEarlier > a.earned then none else some (a.earned-q.usedOrRemovedEarlier)
theorem carry_balance (company : Bool) (q : OneCarry) (v : Nat) :
  available25 company q=some v ↔ q.earlierEligibilityUnusedBalanceNoFederalCarryOrOtherClaimsVerified ∧
  2015 ≤ q.gift.given.year ∧ q.gift.given.year < 2025 ∧
  ∃ a, exclusive company q.gift=some a ∧ a.normalCarryYears=some 15 ∧
      a.earned=v+q.usedOrRemovedEarlier := by
  cases ha : exclusive company q.gift <;> simp [available25,ha]
  have legal := (preservation ..).mp ha
  grind

def alone (available regular floor : Nat) : Aggregate :=
  ⟨⟨2025,false,0,[⟨regular,available,min available (regular-floor)⟩],0,true⟩,
   .noWaiverInAnnualBudget⟩
def petition (company : Bool) (q : OneCarry) (available regular floor : Nat) : Election3870 :=
  let u := alone available regular floor
  let direct := if q.gift.donor == .own then available else 0
  let excess := (Conform.capped u.unit).solelyBecauseOfCap
  ⟨u,[⟨1,authorizedFor company,direct,available-direct,0,excess,false⟩],
      q.electWholePoolOnTimely3870,q.earlierEligibilityUnusedBalanceNoFederalCarryOrOtherClaimsVerified⟩
def heritItem (company : Bool) : Item :=
  ⟨2025,if company then "23630" else "17053.30",true,.tax⟩
def capacities (available regular floor : Nat) : LandHeadroom :=
  ⟨true,regular,floor,available,5000000⟩
theorem classified (company : Bool) :
    classify .chapter42 company (heritItem company) = some .chargeable := by cases company <;> decide +kernel
theorem applies_once (a r f : Nat) :
   checkGroup .chapter42 (alone a r f)=some (Conform.capped (alone a r f).unit) ∧
   (Conform.capped (alone a r f).unit).current=min 5000000 (min a (r-f)) := by
  simp [checkGroup,alone,inForce,testOf,trigger,waiver,governs,Conform.era,
    Conform.belongs,Conform.capped,Conform.otherwiseUsable,Conform.allowance]; omega
theorem exact_heritage (company : Bool) (a r f : Nat) (fixed : company=false → f=0) :
   useHeritage company (capacities a r f) = some (Conform.capped (alone a r f).unit).current := by
  rw [(applies_once ..).2]
  cases company <;> simp_all [useHeritage,Conform.heritage,capacities]
end TaxLaw.ConstructionLaw
