import TaxLaw.AcquiringCompanyOnBothReturns
import TaxLaw.SiteSystems
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
/-- Cal. Const. art. XIII A §2(i)(2),(3). Relation raises a
    rebuttable presumption. The assessor weighs rebuttal independently
    even when the lead agency has supplied the stipulation. -/
inductive Connection where
 | spouse | parent | child | grandparent | grandchild | sibling |
   corporateParent | subsidiary | affiliate | ownsOrControls | ownedOrControlledBy | other
 deriving DecidableEq,Repr,ToJson,FromJson
structure Environmental where
  owner : Bool
  residential : Bool
  healthHazardFromProblemOrRemediation : Bool
  unfitForHabitation : Bool
  unhealthyAndUnsuitableForOccupancy : Bool
  knownToOwnerOrRelatedAtAcquisitionOrConstruction : Bool
  designatedCaliforniaOrFederalHazardOrCleanupSite : Bool
  structuresPresentBeforeAndSubstantiallyDamagedOrDestroyedByCleanup : Bool
  leadAgencyStipulatesNoParticipationOrAcquiescence : Bool
  actualParticipationOrAcquiescence : Bool
  relationshipToActor : Connection
  assessorFindsRebuttalSatisfactory : Bool
  proofOfDesignationAndNonparticipationProvided : Bool
 deriving Repr,ToJson,FromJson
def presumption (p : Environmental) :=
  p.relationshipToActor != .other && !p.assessorFindsRebuttalSatisfactory
def qualifiedLand (x : Environmental) :=
  (if x.residential then x.unfitForHabitation else x.unhealthyAndUnsuitableForOccupancy) &&
  x.healthHazardFromProblemOrRemediation && !x.knownToOwnerOrRelatedAtAcquisitionOrConstruction &&
  x.designatedCaliforniaOrFederalHazardOrCleanupSite &&
  x.structuresPresentBeforeAndSubstantiallyDamagedOrDestroyedByCleanup &&
  x.leadAgencyStipulatesNoParticipationOrAcquiescence
def hasRights (x : Environmental) :=
  x.owner && x.proofOfDesignationAndNonparticipationProvided && qualifiedLand x &&
  !(x.actualParticipationOrAcquiescence || presumption x)
def Requirements (x : Environmental) :=
  x.owner ∧ x.proofOfDesignationAndNonparticipationProvided ∧
  x.healthHazardFromProblemOrRemediation ∧ (x.residential → x.unfitForHabitation) ∧
  (¬x.residential → x.unhealthyAndUnsuitableForOccupancy) ∧
  ¬x.knownToOwnerOrRelatedAtAcquisitionOrConstruction ∧
  x.designatedCaliforniaOrFederalHazardOrCleanupSite ∧
  x.structuresPresentBeforeAndSubstantiallyDamagedOrDestroyedByCleanup ∧
  x.leadAgencyStipulatesNoParticipationOrAcquiescence ∧
  ¬x.actualParticipationOrAcquiescence ∧
  (x.relationshipToActor≠.other → x.assessorFindsRebuttalSatisfactory)
theorem constitutional_criteria (p : Environmental) (v : Bool) :
  some (hasRights p)=some v ↔ (v=true ↔ Requirements p) := by
 simp [hasRights,qualifiedLand,presumption,Requirements];grind
def sibling (proved : Bool) : Environmental :=
 ⟨true,true,true,true,false,false,true,true,true,false,.sibling,proved,true⟩

inductive Revalue where
 | ownership110_1 | manufactured5803 | replacement (under : String) | unchanged
 deriving Repr,ToJson,FromJson
def subjectTo : Revalue → Bool
 | .unchanged=>false
 | .replacement n=>["69.4","69","69.3","69.5","69.6"].contains n
 | _=>true
structure AlternativeSite where
  evidence : Environmental
  moved : Date
  acquiredOrCompleted : Date
  filed : Date
  sameOrIntendedUse : Bool
  bothInCalifornia : Bool
  sameCounty : Bool
  adoptedResolutionEffectiveOn : Option Date
  changeOfOwnership : Revalue
  received74_7 : Bool
  signed63_1or63_2ToKeepOriginalBase : Bool
  soldCashAsIfClean : Nat
  adjusted110_1ToAcquisition : Nat
  replacementCash : Nat
  prefilingTaxUnderNewBaseAndIncreasesCents : Nat
  adjustedTaxCents : Nat
 deriving Repr,ToJson,FromJson
def request (s : AlternativeSite) : Replacement.Contamination :=
 ⟨s.moved,s.acquiredOrCompleted,s.filed,hasRights s.evidence,
   s.evidence.proofOfDesignationAndNonparticipationProvided,
   s.evidence.actualParticipationOrAcquiescence || presumption s.evidence,
   s.sameOrIntendedUse,s.bothInCalifornia,s.sameCounty,s.adoptedResolutionEffectiveOn,
   subjectTo s.changeOfOwnership,s.received74_7 || s.signed63_1or63_2ToKeepOriginalBase,
   s.soldCashAsIfClean,s.adjusted110_1ToAcquisition,s.replacementCash⟩
/-- If granted, §69.4 requires a new original base, recognition of
    old base years under §110.1, supplemental assessment and cancellation
    or refund of excess. The returned date is the effective date. -/
def movedClaim (x : AlternativeSite) :=
  (exposed (request x)).map (·.map (fun v=>(v.1,v.2,x.prefilingTaxUnderNewBaseAndIncreasesCents-x.adjustedTaxCents)))
theorem transferred_relief (s : AlternativeSite) (v : Option (Date × Nat × Nat)) :
  movedClaim s=some v ↔ healthData (request s) ∧
    (v.isSome ↔ Replacement.qualified (request s)) ∧
    (v.isSome → Requirements s.evidence ∧ subjectTo s.changeOfOwnership ∧
      ¬s.received74_7 ∧ ¬s.signed63_1or63_2ToKeepOriginalBase ∧
      v=some (s.acquiredOrCompleted,s.adjusted110_1ToAcquisition,
        s.prefilingTaxUnderNewBaseAndIncreasesCents-s.adjustedTaxCents)) := by
 have h:Replacement.qualified (request s)→Requirements s.evidence ∧ subjectTo s.changeOfOwnership ∧
      ¬s.received74_7 ∧ ¬s.signed63_1or63_2ToKeepOriginalBase:=by
   have auth:hasRights s.evidence ↔ Requirements s.evidence:=(constitutional_criteria ..).mp rfl
   simp [Replacement.qualified,request,←auth];grind
 by_cases p:healthData (request s) <;>by_cases q:Replacement.qualified (request s)
 all_goals simp [movedClaim,exposed,p,q] <;>grind [request]
def relocated (pass : Bool) : AlternativeSite :=
 ⟨sibling pass,⟨2020,9,1⟩,⟨2025,9,1⟩,⟨2025,9,2⟩,true,true,false,some ⟨2025,9,1⟩,.ownership110_1,
   false,false,120000,70000,150000,150000,70000⟩
end TaxLaw.ReplacementLaw
