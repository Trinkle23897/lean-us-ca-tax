import TaxLaw.GuaranteedYield
namespace TaxLaw.BondLaw
open Lean
structure BondTerms where
 bondOrObligation : Bool
 governmentalUnit : Bool
 federalOrAgencyOrInstrumentality : Bool
 ownedByOrForUnit : Bool
 described501c3 : Bool
 exempt501a : Bool
 interestExcluded : Bool
 proceeds : Nat
 reasonableReserveOrReplacement : Nat
 deriving Repr,FromJson,ToJson
structure Labels where
 bond : Bool
 publicUnit : Bool
 publiclyOwned : Bool
 charity : Bool
 exempt : Bool
 net : Nat
 deriving DecidableEq,Repr,FromJson,ToJson
def terms (x : BondTerms) : Option Labels :=
 if x.proceeds<x.reasonableReserveOrReplacement then none else
 let g:=x.governmentalUnit && !x.federalOrAgencyOrInstrumentality
 some ⟨x.bondOrObligation,g,g && x.ownedByOrForUnit,x.described501c3 && x.exempt501a,
       x.interestExcluded,x.proceeds-x.reasonableReserveOrReplacement⟩
theorem terms_of_part (x : BondTerms) (v : Labels) :
 terms x=some v ↔ v.net+x.reasonableReserveOrReplacement=x.proceeds ∧
 v.bond=x.bondOrObligation ∧ (v.publicUnit ↔ x.governmentalUnit ∧ ¬x.federalOrAgencyOrInstrumentality) ∧
 (v.publiclyOwned ↔ x.ownedByOrForUnit ∧ v.publicUnit) ∧
 (v.charity ↔ x.exempt501a ∧ x.described501c3) ∧ v.exempt=x.interestExcluded := by
 cases v; simp [terms];grind

structure Volunteer where
 constitutedAndOperatingToProvideFireOrEmergencyCare : Bool
 obligatedByWrittenSubdivisionFireAgreementInArea : Bool
 providedFireServicesContinuouslySince19810101 : Bool
 deriving Repr,FromJson,ToJson
structure ResponseArea where
 unit : Volunteer
 allOtherFireProviders : List Volunteer
 netProceeds : Nat
 firehouseIncludingRelatedSubordinateLandOrEngine : Nat
 deriving Repr,FromJson,ToJson
def fireService (d : Volunteer) :=
 d.constitutedAndOperatingToProvideFireOrEmergencyCare && d.obligatedByWrittenSubdivisionFireAgreementInArea
def longstanding (d : Volunteer) :=
 fireService d && d.providedFireServicesContinuouslySince19810101
def fireException (z : ResponseArea) :=
 fireService z.unit && (z.allOtherFireProviders.isEmpty ||
 ((z.unit::z.allOtherFireProviders).all longstanding)) &&
 20*z.firehouseIncludingRelatedSubordinateLandOrEngine≥19*z.netProceeds
theorem mutual_coverage (z : ResponseArea) (v : Bool) :
 some (fireException z)=some v ↔
 (v ↔ fireService z.unit ∧
  (∀ d∈z.allOtherFireProviders, longstanding z.unit ∧ longstanding d) ∧
  100*z.firehouseIncludingRelatedSubordinateLandOrEngine≥95*z.netProceeds) := by
 cases h:z.allOtherFireProviders <;> simp [fireException,h,ExclusionLaw.sameAnswer v] <;>grind
def consideredPrivate (z : ResponseArea × Bool × Bool) :=
 z.2.1 && (z.2.2 || !fireException z.1)
theorem approval_and_refunding_survive (x : ResponseArea × Bool × Bool) (v : Bool) :
 some (consideredPrivate x)=some v ↔
 (v ↔ x.2.1 ∧ (fireException x.1 → x.2.2)) := by
 simp [consideredPrivate,ExclusionLaw.sameAnswer v];grind
def neighbors (old : Bool) : ResponseArea :=
 ⟨⟨true,true,true⟩,[⟨true,true,old⟩],1000000,950000⟩
end TaxLaw.BondLaw
