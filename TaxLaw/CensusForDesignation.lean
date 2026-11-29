import TaxLaw.WhenAZoneExists
namespace TaxLaw.StockExclusionLaw
open Lean
open Elections (Poverty Area)
deriving instance Repr,FromJson,ToJson for Area,Poverty
inductive Relief where
 | general | allFirst | allSecond | allThird | specialThird
 deriving DecidableEq,Repr,FromJson,ToJson
structure Tract where
 figures : Poverty
 adjoinsIndependentlyPoor25 : Bool
 oneOfThreeSelectedBySecretary : Bool
 deriving Repr,FromJson,ToJson
def firstFloor (j : Relief) := if j==.allFirst then 1500 else 2000
def secondFloor (j : Relief) := if j==.allSecond then 2000 else 2500
def thirdFloor (j : Relief) (t : Tract) :=
 if j==.allThird then 3000 else if j==.specialThird && t.oneOfThreeSelectedBySecretary then 2500 else 3500
def industrial (t : Tract) :=
 t.figures.population<2000 && t.figures.commercialIndustrialZoningBP>7500 && t.adjoinsIndependentlyPoor25
def meets (k : Round) (t : Tract) (target : Nat) :=
 if supplemental k then industrial t || t.figures.percentageBP≥target
 else Elections.firstTwo t.figures target
def thirdLevel (p : Relief) (t : Tract) :=
 t.figures.population>0 && t.figures.percentageBP≥thirdFloor p t

/-- Use exact basis points from the latest available decennial
    census, or equivalent county divisions. The three specially
    selected tracts, if applicable, refer to the whole nomination.
    Noncontiguous parcel tests may contain a subset of the three. -/
structure District where
 round : Round
 reductionAuthorized : Relief
 tracts : List Tract
 subsetForSeparateParcel : Bool
 appropriateSecretaryAndDataConfirmed : Bool
 deriving Repr,FromJson,ToJson
def measureDistrict (q : District) :=
 let n:=(q.tracts.filter (·.oneOfThreeSelectedBySecretary)).length
 q.appropriateSecretaryAndDataConfirmed && !q.tracts.isEmpty &&
 q.tracts.all (fun t=>t.figures.percentageBP≤10000 && t.figures.commercialIndustrialZoningBP≤10000) &&
 (q.reductionAuthorized==.general || q.round==.community) &&
 (if q.reductionAuthorized==.specialThird then (n==3 || q.subsetForSeparateParcel && n≤3) else n==0)
def secondCount (x : District) :=
 (x.tracts.filter fun t=>meets x.round t (secondFloor x.reductionAuthorized)).length
def thirdCount (x : District) := (x.tracts.filter (thirdLevel x.reductionAuthorized)).length
def povertyPassed (x : District) :=
 x.tracts.all (fun t=>meets x.round t (firstFloor x.reductionAuthorized)) &&
 10*secondCount x≥9*x.tracts.length && (supplemental x.round || 2*thirdCount x≥x.tracts.length)
def poverty (x : District) := if measureDistrict x then some (povertyPassed x) else none
theorem tracts_not_people (x : District) (v : Bool) :
 poverty x=some v ↔ measureDistrict x ∧
 (v=true ↔ (∀ t∈x.tracts,meets x.round t (firstFloor x.reductionAuthorized)) ∧
   (9*x.tracts.length+9)/10≤secondCount x ∧
   (¬supplemental x.round → (x.tracts.length+1)/2≤thirdCount x)) := by
 cases v <;>simp [poverty,povertyPassed] <;>grind

def levels (x : Round × Tract) :=
 (meets x.1 x.2 2000,meets x.1 x.2 2500,thirdLevel .general x.2)
def deemedForFirstTwo (r : Round) (t : Tract) :=
 if supplemental r then industrial t else
   t.figures.population==0 || t.figures.population<2000 && t.figures.commercialIndustrialZoningBP>7500
theorem industrial_exception (x : Round × Tract) (v : Bool × Bool × Bool) :
 some (levels x)=some v ↔
 (v.1=true ↔ deemedForFirstTwo x.1 x.2 ∨ x.2.figures.percentageBP≥2000) ∧
 (v.2.1=true ↔ deemedForFirstTwo x.1 x.2 ∨ x.2.figures.percentageBP≥2500) ∧
 (v.2.2=true ↔ x.2.figures.population>0 ∧ x.2.figures.percentageBP≥3500) := by
 rcases v with ⟨a,b,c⟩
 cases h:supplemental x.1 <;> simp [levels,meets,thirdLevel,thirdFloor,deemedForFirstTwo,h,Elections.firstTwo] <;>grind
def counted (n : Nat) : Tract := ⟨⟨1399,n,7600⟩,false,false⟩
def blocks (k : Round) : District :=
 ⟨k,.general,[counted 3500,counted 2100],false,true⟩
end TaxLaw.StockExclusionLaw
