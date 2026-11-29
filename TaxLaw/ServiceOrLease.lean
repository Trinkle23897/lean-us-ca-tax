import TaxLaw.SpecialServiceFacility
namespace TaxLaw.DefinitionLaw
open Lean
structure Arrangement where
 claimsToProvideService : Bool
 plant : Plant
 incidentsOfRecipientOrRelated : List Incident
 housing : Option LowHousing
 ordinary : Option Weighed
 deriving Repr,ToJson,FromJson
def validHousing (h : LowHousing) :=
  h.units>0 && h.unitsLeasedToHouseholdsOfPrior167k≤h.units
def HousingCarveout (h : LowHousing) :=
 h.property1250A1BiThroughIv ∧ h.operatedByOrFor501c3Or4 ∧
   100*h.unitsLeasedToHouseholdsOfPrior167k≥80*h.units
def serviceByLaw (x : Arrangement) :=
 x.claimsToProvideService && specialPlant x.plant && !x.incidentsOfRecipientOrRelated.any adverse
inductive Treatment where
 | subsectionInapplicable
 | mandatoryService
 | ordinaryReviewOfContract (lease : Bool)
 | ordinaryReviewOfOtherArrangement (lease : Bool)
 deriving Repr,ToJson,DecidableEq
def atReview (x : Arrangement) (w : Weighed) :=
 if x.claimsToProvideService then Treatment.ordinaryReviewOfContract w.properlyLease
 else .ordinaryReviewOfOtherArrangement w.properlyLease
def leased (x : Arrangement) : Option Treatment :=
 if !x.housing.all validHousing then none
 else if x.housing.any exemptLow then some .subsectionInapplicable
 else if serviceByLaw x then some .mandatoryService
 else (x.ordinary.filter Weighed.allRelevantOrAnalogousFactorsConsidered).map (atReview x)
def StatutoryService (x : Arrangement) :=
 x.claimsToProvideService ∧ specialPlant x.plant ∧ ∀ t∈x.incidentsOfRecipientOrRelated, t∉forbiddenTerms
def Housed (x : Arrangement) := ∃ h, x.housing=some h ∧ HousingCarveout h
theorem decision_by_priority (x : Arrangement) (v : Treatment) :
 leased x=some v ↔ x.housing.all validHousing ∧
   ((Housed x ∧ v=.subsectionInapplicable) ∨
    (¬Housed x ∧ StatutoryService x ∧ v=.mandatoryService) ∨
    (¬Housed x ∧ ¬StatutoryService x ∧
       ∃ w, x.ordinary=some w ∧ w.allRelevantOrAnalogousFactorsConsidered ∧ v=atReview x w)) := by
 have h : x.housing.any exemptLow=true ↔ Housed x := by
    cases s:x.housing <;> simp [s,exemptLow,HousingCarveout,Housed];grind
 have k : serviceByLaw x=true ↔ StatutoryService x := by
    simp [serviceByLaw,StatutoryService,←exceptions_to_exception,and_assoc]
 have t : (x.ordinary.filter Weighed.allRelevantOrAnalogousFactorsConsidered).map (atReview x)=some v ↔
         ∃ w, x.ordinary=some w ∧ w.allRelevantOrAnalogousFactorsConsidered ∧ v=atReview x w := by
    cases a:x.ordinary <;>simp [Option.filter];grind
 rw [←h,←k,←t]
 unfold leased;grind
def works (fixedSale : Bool) : Arrangement :=
 ⟨true,.operatingStorage48c6 2024,[.aloneInspectionSovereigntyOrBreach,
   .nonperformance true true true false,.optionOrObligationBuyAnyPortion true (!fixedSale)],none,none⟩
theorem no_lease_by_negative :
 leased (works false)=some .mandatoryService ∧ leased (works true)=none := by decide +kernel
end TaxLaw.DefinitionLaw
