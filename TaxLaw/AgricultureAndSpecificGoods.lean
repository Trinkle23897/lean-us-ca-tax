import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products

def worksAtLeastHalf (eligible total : Nat) :=
 total > 0 && eligible ≤ total && eligible ≥ total - eligible

theorem half_of_time (eligible total : Nat) :
 worksAtLeastHalf eligible total=atleastHalf eligible total := by
 simp [worksAtLeastHalf,atleastHalf];grind

def availableIfResold : FarmItem → Bool
 | .feed | .seedsPlants | .fertilizerAppliedToLand => true
 | _ => false

def industrialTerms : Sector → Terms
 | .superiorLaw prohibited => claim "6352" prohibited
 | .utility service => claim "6353" service
 | .lpg home farm gallons => claim "6353" (home || farm) (gallons < 30)
 | .water home gallons => claim "6353" home (gallons < 50)
 | .calGold officialIssue => claim "6354" officialIssue
 | .bullion metals exchange cents => claim "6355" (metals && exchange) (cents < 200000)
 | .builderVessel builder tons => claim "6356" builder (tons ≤ 1000) .exemptSale
 | .farmTool code implement hours total => claim "6356.5" (implement && 111 ≤ code && code ≤ 291)
       (!worksAtLeastHalf hours total) (.specifiedRate 50000)
 | .timber owner offRoad hours total => claim "6356.6" (owner && offRoad)
       (!worksAtLeastHalf hours total) (.specifiedRate 50000)
 | .aircraftFuel motor taxed => claim "6357" motor (!taxed)
 | .motorFuel def7326 => claim "6357.7" def7326 false (.specifiedRate 50000)
 | .farm item food regularSale => claim "6358" (food || regularSale)
       (!food && !availableIfResold item)
 | .biomass organic waste gas => claim "6358.1" (organic || waste || gas)
       (!organic && !waste) .exemptBoth .exemptUse
 | .litter production fertilizer => claim "6358.2" production (!fertilizer)
 | .additive disease qualified => claim "6358.4" disease (!qualified)
 | .horse fertile solelyBreed => claim "6358.5" fertile (!solelyBreed) (.specifiedRate 50000)
 | .container reused empty exempt full food =>
     claim "6364" (exempt || food || (if reused then full else empty))
 | .blood qualifies => claim "6364.5" qualifies
 | .species listedSpecies zoos => claim "6366.5" listedSpecies (!zoos)
 | .railFreight route => claim "6368.5" route
 | .passenger caltrans obtained => claim "6368.7" caltrans (!obtained)
 | .optionEnd repeal qualified exercise => claim "6368.9" (repeal && qualified) (!exercise)
 | .usedHome mobile floating => claim "6379" (mobile || floating)
 | .space launch capable dedicated _ => claim "6380" (capable || dedicated) (!launch)

theorem industry_rule (x : Sector) : sector x = (industrialTerms x).classify := by
 cases x with
 | farm item food resale =>
   cases item <;> simp [sector,industrialTerms,Terms.classify,claim,on,farmGrant,availableIfResold] <;> grind
 | _ => simp [sector,industrialTerms,Terms.classify,claim,on,half_of_time,sicFarm] <;> grind

/-- Ordinary 2025 inputs. For the existing bullion price-bill use
case the qualifying market value and consideration coincide. -/
def commodity (k : String) (q : Sector) := byNumber k (sector q)

theorem individual_products (k : String) (q : Sector) (v : Effect) :
 commodity k q=some v ↔ entitlement (industrialTerms q) k v := by
 rw [commodity,industry_rule,authorized_effect]

theorem retained_tax_for_partial_exemption (r : Nat) (hr : r ≥ 72500) :
    r-50000=22500+(r-72500) := by omega

theorem one_sided_builder (byBuilder : Bool) (tons : Nat) :
 reliefScope .taxableUse (sector (.builderVessel byBuilder tons)).effect=false := by
 simp [sector,on]; split <;> rfl
end TaxLaw.SaleExemptionsLaw
