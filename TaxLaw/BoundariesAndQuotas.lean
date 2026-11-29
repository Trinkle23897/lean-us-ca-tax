import TaxLaw.CensusForDesignation
namespace TaxLaw.StockExclusionLaw
open Lean
open Elections (Area)
def agency (x : Area) :=
 (Elections.agriculturalSecretary x,Elections.populationBound x)
theorem rural_or_urban (x : Area) (v : Bool × Nat) :
 some (agency x)=some v ↔
 (v.1=true ↔ x.outsideMSA ∨ x.agricultureUponConsultation) ∧
 v.2=if v.1 then 30000 else min 200000 (max 50000 (x.mostPopulousCity/10)) := by
 cases v; simp [agency,Elections.agriculturalSecretary,Elections.populationBound];grind

structure Location where
 extentAfterPermittedOmissions : Area
 district : District
 centralDistrictTractsBP : List Nat
 numberOfOmittedIndustrialParcels : Nat
 omittedAcres : Nat
 allOmittedCommercialOrIndustrialEligible : Bool
 singleRuralEmigrationDesignationBySecretary : Bool
 criteriaAndExclusionsConfirmed : Bool
 deriving Repr,FromJson,ToJson
def exclusionsValid (x : Location) :=
 x.criteriaAndExclusionsConfirmed && !x.district.subsetForSeparateParcel &&
 (if x.numberOfOmittedIndustrialParcels==0 then x.omittedAcres==0
  else supplemental x.district.round && x.numberOfOmittedIndustrialParcels≤3 &&
       0<x.omittedAcres && x.omittedAcres≤2000 && x.allOmittedCommercialOrIndustrialEligible)
def bounds (x : Location) :=
 let a:=x.extentAfterPermittedOmissions
 let r:=Elections.agriculturalSecretary a
 let limit:=if x.district.round==.community then 3000 else 3500
 a.distressedAndDistrictCondition && a.separateParcelPovertyOK &&
 a.squareMilesHundredths≤(if r then 100000 else 2000) &&
 0<a.contiguousStates && a.contiguousStates≤(if r then 3 else 2) &&
 0<a.parcels && a.parcels≤(if r && a.contiguousStates>1 then 1 else 3) &&
 x.centralDistrictTractsBP.all (fun n=>n≥limit && n≤10000)
def alternativeCensus (x : Location) :=
 if supplemental x.district.round then
    x.singleRuralEmigrationDesignationBySecretary && Elections.agriculturalSecretary x.extentAfterPermittedOmissions
 else x.extentAfterPermittedOmissions.qualifyingAlaskaHawaiiBlockGroups
def areaOK (x : Location) :=
 let a:=x.extentAfterPermittedOmissions
 a.nominatedPopulation≤Elections.populationBound a && (a.qualifyingAlaskaHawaiiBlockGroups || bounds x)
def permittedLocation (x : Location) :=
 if !exclusionsValid x then none else
 if !areaOK x then some false
 else if alternativeCensus x then some true else poverty x.district
def Locatable (x : Location) :=
 let a:=x.extentAfterPermittedOmissions
 a.nominatedPopulation≤Elections.populationBound a ∧ (a.qualifyingAlaskaHawaiiBlockGroups ∨ bounds x)
theorem cannot_relax_population (x : Location) (v : Bool) :
 permittedLocation x=some v ↔ exclusionsValid x ∧
 (Locatable x → ¬alternativeCensus x → measureDistrict x.district) ∧
 (v=true ↔ Locatable x ∧ (alternativeCensus x ∨ povertyPassed x.district)) := by
 have k:areaOK x=true ↔ Locatable x:=by simp [areaOK,Locatable]
 rw [←k]
 cases v <;>cases g:areaOK x <;>cases e:alternativeCensus x <;>simp [permittedLocation,g,e,poverty]

/-- Counts after the proposed designation. Replacement increments
    are by character, for third-round §1400E(e) losses only. -/
structure Allotment where
 round : Round
 urban : Nat
 rural : Nat
 urbanPopulation : Nat
 includesCityAtMost500k : Bool
 includesBistateAreaAtMost50k : Bool
 ruralLosses : Nat
 urbanLosses : Nat
 deriving Repr,ToJson,FromJson
def seats (x : Allotment) : Nat × Nat :=
 match x.round with
 | .community =>(65,30)
 | .first =>(6,3)
 | .added951 =>(8,3)
 | .second =>(15,5)
 | .third =>(7+x.urbanLosses,2+x.ruralLosses)
def basicZone (k : Round) := k==.first || k==.added951
def combinedCeiling (k : Round) := if k==.first then 750000 else 1000000
def quota (x : Allotment) :=
 x.urban≤(seats x).1 && x.rural≤(seats x).2 &&
 (!basicZone x.round || (x.urbanPopulation≤combinedCeiling x.round &&
    (x.urban != (seats x).1 || x.includesCityAtMost500k && x.includesBistateAreaAtMost50k)))
theorem numerical_conditions (x : Allotment) (v : Bool) :
 some (quota x)=some v ↔
 (v=true ↔ x.urban≤(seats x).1 ∧ x.rural≤(seats x).2 ∧
   (basicZone x.round → x.urbanPopulation≤combinedCeiling x.round ∧
      (x.urban=(seats x).1 → x.includesCityAtMost500k ∧ x.includesBistateAreaAtMost50k))) := by
 cases v <;>simp [quota] <;>grind
def island (n : Nat) : Location :=
 ⟨⟨true,false,0,n,220000,1,1,true,true,true⟩,blocks .first,[],0,0,false,false,true⟩
end TaxLaw.StockExclusionLaw
