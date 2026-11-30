import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
/-! Meals and human food supplied by, or under the auspices of,
the specified organization. The underlying educational, US-carrier
commerce and constitutional classifications are factual inputs. -/
def serviceTerms : SpecialMeal → Terms
 | .air interstate toOrBy heated forPassenger =>
     claim "6359.1" (interstate && toOrBy && heated) (!forPassenger)
 | .school provider student venue => claim "6363" (provider && student)
     (venue != .noCharge && venue != .nationalOrStateParkOrMonument)
 | .worship qualified event used => claim "6363.5" (qualified && event) (!used)
 | .facility consumes allowed => claim "6363.6" consumes (!allowed)
 | .seniorResidence consumes flat age publicFinance =>
     claim "6363.6" consumes (!publicFinance && (!flat || age<62))
 | .delivered nonprofit homebound => claim "6363.7" nonprofit (!homebound)
 | .veteran nonprofit event used => claim "6363.8" (nonprofit && event) (!used)

theorem item_and_provider (x : SpecialMeal) :
 on (mealProvision x) (specialMeal x) = (serviceTerms x).classify := by
 cases x <;> simp [on,mealProvision,specialMeal,serviceTerms,Terms.classify,claim] <;> grind

def mealEffect (k : String) (x : SpecialMeal) := byNumber k (on (mealProvision x) (specialMeal x))

theorem statutory_meals (k : String) (x : SpecialMeal) (v : Effect) :
 mealEffect k x=some v ↔ entitlement (serviceTerms x) k v := by
 rw [mealEffect,item_and_provider,authorized_effect]

inductive FacilityType where
 | health1250 (licensed1253 exempt1270a federal : Bool)
 | community1502 (licensed1508 selected1506 exclusivelyForPlacedPersons exempt1505f federal : Bool)
 | residential1569 (licensed156910 exempt1569145 federal : Bool)
 | residence (monthlyPrincipal : Bool) (youngest : Nat) (primarilyOlder stateOrFederalProgram : Bool)
 | recovery11834 (alcohol licensed1183430 : Bool)
 deriving Repr, ToJson, FromJson

def residentFood (d : Nat) (consumedByPatientOrResident : Bool) : FacilityType → SpecialMeal
 | .health1250 a b c | .residential1569 a b c => .facility consumedByPatientOrResident (a || b || c)
 | .community1502 a b c e f => .facility consumedByPatientOrResident (a || (b && c) || e || f)
 | .residence flat age older financing => .seniorResidence consumedByPatientOrResident flat age (older && financing)
 | .recovery11834 alcohol license =>
     .facility consumedByPatientOrResident (license && (!alcohol || 19850101≤d))

structure ResidentOrder where
 date : California.Date
 facility : FacilityType
 furnishedToAndConsumedByResidentOrPatient : Bool
 deriving Repr, ToJson, FromJson

def mealOf (x : ResidentOrder) := residentFood x.date.stamp x.furnishedToAndConsumedByResidentOrPatient x.facility
def nursingDinner (x : ResidentOrder) :=
 if x.date.valid then mealEffect "6363.6" (mealOf x) else none

theorem licensed_housing (x : ResidentOrder) (e : Effect) :
 nursingDinner x=some e ↔ x.date.valid ∧ entitlement (serviceTerms (mealOf x)) "6363.6" e := by
 simp [nursingDinner,statutory_meals]

def communityMeal (strict : Bool) : ResidentOrder :=
 ⟨⟨2025,6,1⟩,.community1502 false true strict false false,true⟩
end TaxLaw.SaleExemptionsLaw
