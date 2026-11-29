import TaxLaw.DirectBeneficiary
namespace TaxLaw.BondLaw
open Lean
structure Principal where
 lossDisallowed267 : Bool
 lossDisallowed707b : Bool
 controlled1563SubstitutingStrictMajority : Bool
 government : Bool
 groupParticipatesFundsOrAssistsIssuance : Bool
 groupProvidesPropertyFranchiseTrademarkOrName : Bool
 deriving Repr,FromJson,ToJson
def relatedPrincipal (x : Principal) :=
 (x.lossDisallowed267 || x.lossDisallowed707b || x.controlled1563SubstitutingStrictMajority,
 !x.government && x.groupParticipatesFundsOrAssistsIssuance && x.groupProvidesPropertyFranchiseTrademarkOrName)
theorem separate_relationship_and_principal (x : Principal) (v : Bool × Bool) :
 some (relatedPrincipal x)=some v ↔
 (v.1 ↔ x.lossDisallowed267 ∨ x.lossDisallowed707b ∨ x.controlled1563SubstitutingStrictMajority) ∧
 (v.2 ↔ x.groupProvidesPropertyFranchiseTrademarkOrName ∧ x.groupParticipatesFundsOrAssistsIssuance ∧ ¬x.government) := by
 rcases v with ⟨a,b⟩
 simp [relatedPrincipal,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b]; grind
structure Lots where
 otherwiseOneIssue : Bool
 separateLots : Bool
 facilities : Nat
 multistate : Bool
 commonPrincipalIncludingRelated : Bool
 sameBuildingEnclosedMallOrSubstantialSharedStrip : Bool
 deriving Repr,FromJson,ToJson
def mustCombine (x : Lots) :=
 x.sameBuildingEnclosedMallOrSubstantialSharedStrip ||
 (x.otherwiseOneIssue && (!x.separateLots || (x.facilities≥2 && (x.multistate || x.commonPrincipalIncludingRelated))))
theorem common_facilities_merge (x : Lots) (v : Bool) :
 some (mustCombine x)=some v ↔ (¬v ↔
 ¬x.sameBuildingEnclosedMallOrSubstantialSharedStrip ∧ (x.otherwiseOneIssue →
 x.separateLots ∧ (x.facilities<2 ∨ (¬x.multistate ∧ ¬x.commonPrincipalIncludingRelated)))) := by
 simp [mustCombine,ExclusionLaw.sameAnswer v];grind
inductive Place where
 | municipality (id : String)
 | unincorporated (county : String)
 deriving DecidableEq,Repr,FromJson,ToJson
structure Continuing where
 otherwiseQualifiedUnder144a1OrPredecessor : Bool
 primaryLocationAtIssue : Place
 sameOrRelatedPrincipalUser : Bool
 exemptBondsOutstandingAtIssue : Nat
 currentRedemptionUsingNewNetProceeds : Nat
 farmPropertyToSameOrRelatedUser : Nat
 deriving Repr,FromJson,ToJson
-- The additional farm rule counts proceeds of prior issues even
-- when there is no outstanding debt. No municipal limit there.
def priorPair (x : Place × Continuing) :=
 let s:=x.2
 if s.otherwiseQualifiedUnder144a1OrPredecessor && s.sameOrRelatedPrincipalUser
 then (if s.primaryLocationAtIssue==x.1 then s.exemptBondsOutstandingAtIssue-s.currentRedemptionUsingNewNetProceeds else 0,
       s.farmPropertyToSameOrRelatedUser) else (0,0)
theorem principal_and_place (x : Place × Continuing) (v : Nat × Nat) :
 some (priorPair x)=some v ↔
 if x.2.otherwiseQualifiedUnder144a1OrPredecessor ∧ x.2.sameOrRelatedPrincipalUser then
  v.2=x.2.farmPropertyToSameOrRelatedUser ∧
  (if x.1=x.2.primaryLocationAtIssue then v.1=x.2.exemptBondsOutstandingAtIssue-x.2.currentRedemptionUsingNewNetProceeds else v.1=0)
 else v=(0,0) := by
 rcases v with ⟨a,b⟩;simp [priorPair];grind
end TaxLaw.BondLaw
