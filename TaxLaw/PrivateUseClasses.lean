import TaxLaw.BondedEducation
namespace TaxLaw.BondLaw
open Lean
inductive Use where
 | retailFoodDrink | carSalesService | recreation
 | golf | countryClub | massage | tennis | skating | racquetSport | hotTub | tanning | racetrack
 | airplane | exclusivelyEquippedFixedWingMedical4261 | luxuryBox | healthClub
 | primarilyGambling | otherwiseUsedForGambling | offPremisesLiquorStore | other
 deriving DecidableEq,Repr,FromJson,ToJson
def quarterSmall : List Use := [.retailFoodDrink,.carSalesService,.recreation]
def barredSmall : List Use := [.golf,.countryClub,.massage,.tennis,.skating,.racquetSport,.hotTub,.tanning,.racetrack]
def barredArea : List Use :=
 [.golf,.countryClub,.massage,.hotTub,.tanning,.racetrack,.primarilyGambling,.otherwiseUsedForGambling,.offPremisesLiquorStore]
def barredGeneral : List Use := [.airplane,.luxuryBox,.healthClub,.primarilyGambling,.offPremisesLiquorStore]
-- A facility may match more than one description. Classify its
-- cost once for each separate test. Land counts for redevelopment.
structure Restriction where
 countsAgainstQuarterSmall : Bool
 barsSmall : Bool
 countsAgainstQuarterArea : Bool
 barsArea : Bool
 bars147 : Bool
 deriving DecidableEq,Repr,ToJson
def restricted (x : List Use × Bool) : Restriction :=
 let a:=x.1.any quarterSmall.contains
 let b:=x.1.any barredSmall.contains
 let c:=x.1.any barredGeneral.contains
 ⟨a,b,a||b||c,x.1.any barredArea.contains,
    x.1.any (fun k=>barredGeneral.contains k && (!x.2 || k != .healthClub))⟩
theorem use_by_category (x : List Use × Bool) (v : Restriction) :
 some (restricted x)=some v ↔
 (v.countsAgainstQuarterSmall ↔ ∃ k∈x.1,k∈quarterSmall) ∧
 (v.barsSmall ↔ ∃ k∈x.1,k∈barredSmall) ∧
 (v.countsAgainstQuarterArea ↔ v.countsAgainstQuarterSmall ∨ v.barsSmall ∨ ∃ k∈x.1,k∈barredGeneral) ∧
 (v.barsArea ↔ ∃ k∈x.1,k∈barredArea) ∧
 (v.bars147 ↔ ∃ k∈x.1,k∈barredGeneral ∧ (¬x.2 ∨ k≠.healthClub)) := by
 rcases v with ⟨a,b,c,d,e⟩
 simp [restricted,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c,
  ExclusionLaw.sameAnswer d,ExclusionLaw.sameAnswer e];grind
theorem no_blanket_sports_ban :
 (restricted ([.skating],false)).barsSmall ∧ ¬(restricted ([.skating],false)).barsArea ∧
 (restricted ([.skating],false)).countsAgainstQuarterArea ∧
 ¬(restricted ([.healthClub],true)).bars147 ∧ (restricted ([.healthClub,.luxuryBox],true)).bars147 := by decide +kernel
end TaxLaw.BondLaw
