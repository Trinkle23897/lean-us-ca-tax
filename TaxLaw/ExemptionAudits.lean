import TaxLaw.EntityTimeliness
namespace TaxLaw.ParcelClaims
open SourceReading Procedure Merchants Lean
structure County where
  adopted : Option Date
  repealed : Option Date
  decision : Date
def inForce (q : County) :=
 q.adopted.any (fun d => (followingLien d).stamp≤q.decision.stamp) &&
 !q.repealed.any (fun d => d.stamp≤q.decision.stamp)
structure AuditFacts where
  county : County
  coveredClaimAndYear : Bool
  informationThroughAssessor : Bool
  refusedValidWrittenDemand : Bool
  previouslyGranted : Bool
  indicatedWrongDenial : Bool
  redeterminedEligible : Bool
  errorNoticeReceived : Option Date
  paid : Bool
def active (x : AuditFacts) := inForce x.county && x.coveredClaimAndYear
def demand (x : AuditFacts) := active x && !x.informationThroughAssessor
def refused (x : AuditFacts) := demand x && x.refusedValidWrittenDemand
def restore (x : AuditFacts) :=
 let notice := active x && x.indicatedWrongDenial
 let amend := notice && x.redeterminedEligible
 (notice,amend,if amend && x.paid then x.errorNoticeReceived.map (California.Statute.plusDays 30) else none)
theorem no_local_default (q : AuditFacts) (h : q.county.adopted=none) :
 demand q = false ∧ refused q = false := by simp [refused,demand,active,inForce,h]

inductive Incident where
 | palisades | eaton | hurst | lidia | sunset | woodley | mountain | franklin | other
 deriving DecidableEq,ToJson,FromJson,Repr
structure Restoration where
  fire : Incident
  year : Nat
  emergency : Bool
  exemptIn2025 : Bool
  lostExclusivePurposeDueToDamage : Bool
  lienYear : Nat
  sameOwnershipSinceCommencement : Bool
  documentedViableIntentRebuildResume : Bool
  documentedProgressWithAnnualFilings : Bool
  beginningByDeadline : Option Bool
  deriving Repr,ToJson,FromJson
def namedIncident (p : Restoration) :=
 match p.fire with
 | .other => false
 | .mountain | .franklin => p.year==2024
 | _ => p.year==2025
def preliminary (p : Restoration) :=
 namedIncident p && p.emergency && p.exemptIn2025 && p.lostExclusivePurposeDueToDamage &&
 2025≤p.lienYear && p.lienYear≤2033 && p.sameOwnershipSinceCommencement &&
 p.documentedViableIntentRebuildResume && p.documentedProgressWithAnnualFilings
/-- Conditional reading for this section alone. Submitting ongoing plans
    does not by itself prove a future statutory condition. -/
def purpose (p : Restoration) :=
 if preliminary p then p.beginningByDeadline else some false
theorem plans_unsettled (p : Restoration) (h : preliminary p) (b : p.beginningByDeadline = none) :
 purpose p = none := by simp [purpose,h,b]
theorem short_survival (p : Restoration) (late : p.lienYear>2033) :
 purpose p = some false := by simp [purpose,preliminary,Nat.not_le.mpr late]
def commencement : Article "CA:280" :=
  ⟨direct active (fun _ => "Audit current and assessable prior covered years starting July 1 or later.")⟩
def extent : Article "CA:281" :=
  ⟨direct active (fun _ => "The county auditor determines required audit procedures and extent.")⟩
def compulsion : Article "CA:282" :=
  ⟨onFacts demand⟩
def disallow : Article "CA:282.5" :=
  ⟨direct refused (fun q => ("Disallow",q.previouslyGranted))⟩
def redetermination : Article "CA:283" :=
  ⟨onFacts restore⟩
def mistakenGrant : Article "CA:284" :=
  ⟨direct (fun q : AuditFacts × Bool => active q.1 && q.2)
    (fun _ => "Notify assessor of indicated erroneous veteran exemption.")⟩
def adoption : Article "CA:285" :=
  ⟨onFacts inForce⟩
def officer : Article "CA:286" :=
  ⟨ifInScope "County auditor, auditor-controller or director of finance counts as auditor."⟩
def protectedRebuilding : Article "CA:287" :=
  ⟨onFacts purpose⟩
end TaxLaw.ParcelClaims
