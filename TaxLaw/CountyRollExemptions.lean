import TaxLaw.HomeClaimWindows
import TaxLaw.AnnualExemptionNotice
import TaxLaw.MapEvidence

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ParcelClaims
open California (Date)
namespace RollFormat
deriving instance Repr, ToJson, FromJson for ParcelClaims.County, AuditFacts
end RollFormat

def countyAdoptionRows (c : ParcelClaims.County) : List EstimateLine :=
  [taxUnless true c.adopted.isSome "Article inoperative without local election.",
   quarterDate c.adopted.isSome (followingLien (c.adopted.getD c.decision)) ++
     taxLine (inForce c) "Auditor article in force."]
def countyDemandRows (c : AuditFacts) : List EstimateLine :=
  let access := taxLine (active c) "Reasonable-time access to germane records in assessor's office."
  [taxLine (demand c) "Make written demand for testimony and pertinent papers from veteran or spouse.",
   access,access]

def exemptRecoveryRows (c : Restoration) : List EstimateLine :=
  [taxLine (purpose c == some true) "Deem property exclusively used for its exempt purposes." ++
     missingEstimate (purpose c).isNone "Determine commencement of reconstruction by the cutoff.",
   metTest c.sameOwnershipSinceCommencement,metTest c.documentedViableIntentRebuildResume,
   metTest c.documentedProgressWithAnnualFilings,
   metTest (c.beginningByDeadline == some true) ++ quarterDate (preliminary c) ⟨2033,12,31⟩,
   taxLine (c.lienYear≥2025 && c.lienYear≤2033) "Lien date within operative period.",
   quarterDate true ⟨2033,12,31⟩ ++ taxLine (c.lienYear>2033) "Repealed."]

structure CountyTaxMap where
  completeAccurateHeldOrPreparedUnderCode : Bool
  boardApproved : Bool
  reassignedIdsOrPages : Bool
  lookupAllYears : Bool
  assessorHeldAt19370827AssessmentOnly : Bool
  conveyance : Bool
  recordedSameCounty : Bool
  deriving Repr, ToJson, FromJson
namespace CountyTaxMap
def approved (c : CountyTaxMap) :=
  c.completeAccurateHeldOrPreparedUnderCode &&
    (c.boardApproved || (c.assessorHeldAt19370827AssessmentOnly && !c.reassignedIdsOrPages)) &&
    (!c.reassignedIdsOrPages || c.lookupAllYears)
def referenceAllowed (c : CountyTaxMap) :=
  EscapeRoll.describes (.county c.approved c.conveyance c.recordedSameCounty)
def rows (c : CountyTaxMap) : List EstimateLine :=
  [taxLine c.approved "Authorize parcel map identifiers. Assessor displays the map or copy continuously.",
   taxLine c.referenceAllowed "May describe the land by this map reference.",
   taxLine c.assessorHeldAt19370827AssessmentOnly "Deem original numbering or lettering approved."]
end CountyTaxMap

def firstAuditCounty : ParcelClaims.County := ⟨some ⟨2025,2,1⟩,none,⟨2026,1,1⟩⟩
def requestPapers : AuditFacts := ⟨firstAuditCounty,true,false,false,true,false,false,none,false⟩
def rebuildEaton (year : Nat) (begun : Option Bool) : Restoration :=
  ⟨.eaton,2025,true,true,true,year,true,true,true,begun⟩
def unrecordedPage : CountyTaxMap := ⟨true,true,true,true,false,true,false⟩
theorem rebuilding_deadline_matters :
    purpose (rebuildEaton 2033 none)=none ∧
    purpose (rebuildEaton 2033 (some true))=some true ∧
    purpose (rebuildEaton 2034 (some true))=some false := by decide
theorem tax_reference_may_need_recording :
    unrecordedPage.referenceAllowed=false ∧
    ({unrecordedPage with conveyance:=false}).referenceAllowed=true := by decide

end TaxLaw.IncomeDeductionsLaw
