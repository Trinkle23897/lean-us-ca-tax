import TaxLaw.EmergencyTimeUnderFederalLaw
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (Evidence18572 Impacted)
deriving instance Repr, ToJson, FromJson for Evidence18572

-- Relief does not automatically follow the federal end date. The
-- Director sets the state end, then FTB processes the individual request.
-- When there is no state postponement, establish the controlling start
-- date for the additional period separately.
structure DirectorRelief where
  declaration : Date
  qualifiedUnderFederalDisasterRule : Bool
  governorEmergencyAndDirectorFoundAffected : Bool
  directorDeterminedPostponement : Bool
  stateExpiresOrDeterminedStart : Option Date
  federalPostponementEnd : Date
  missedCoveredReturnPaymentOrFee : Bool
  properFTBRequest : Bool
  ftbRequestedEvidence : Bool
  disasterRelatedEvidenceForApplicant : Evidence18572
  deriving Repr, ToJson, FromJson

def amended18572 (c : DirectorRelief) :=
   c.declaration.valid && c.declaration.stamp≥20240627

def impactedFacts (x : DirectorRelief) : Impacted :=
  let directed := x.directorDeterminedPostponement &&
       (x.qualifiedUnderFederalDisasterRule || x.governorEmergencyAndDirectorFoundAffected)
  ⟨amended18572 x && directed && x.stateExpiresOrDeterminedStart.any Date.valid &&
     x.federalPostponementEnd.valid,
   x.stateExpiresOrDeterminedStart.getD x.declaration,x.federalPostponementEnd,
   x.missedCoveredReturnPaymentOrFee,x.properFTBRequest,x.ftbRequestedEvidence,x.disasterRelatedEvidenceForApplicant⟩

def stateAdditional (x : DirectorRelief) := Returns.additional (impactedFacts x)

theorem evidence_on_request (c : DirectorRelief) (interval : Date × Date)
    (ok : stateAdditional c = some interval) :
    c.properFTBRequest ∧ c.directorDeterminedPostponement ∧
    (c.ftbRequestedEvidence → c.disasterRelatedEvidenceForApplicant ≠ .none) := by
   have r := Returns.requires_request (impactedFacts c) interval ok
   simp [impactedFacts] at r
   grind

def stateEmergency (s : DirectorRelief) : Plan DeadlineEffect :=
   let active := amended18572 s
   let q := impactedFacts s
   let granted := (stateAdditional s).isSome
   let proofOf := fun (kind : Evidence18572) (msg : String) =>
      deadlineRule (active && s.disasterRelatedEvidenceForApplicant==kind) false msg
   ⟨"18572",[
    [deadlineRule s.qualifiedUnderFederalDisasterRule false
       "Apply §7508A subject to state differences and the Director's determination."],
    [deadlineRule s.governorEmergencyAndDirectorFoundAffected false
       "Include taxpayer found by Director affected by the Governor's state of emergency."],
    [deadlineRule active false "Director of Finance determines postponement."],
    [clause granted False (.range "Additional California relief on request" q.stateEnd q.federalEnd)],
    [deadlineRule active false "Use additional-period definitions for subdivision (d)."],
    [deadlineRule granted false "Additional period begins at state expiration, if any, and ends at federal expiration."],
    [issueDate active "Federal expiration under Treas. Reg. §301.7508A-1(d)(3)" (some q.federalEnd)],
    [deadlineRule granted false "Impacted taxpayer eligible for additional period."],
    [deadlineRule (q.coveredAndDirectorDetermination && q.missedReturnOrPayment) false
        "Otherwise covered filer missed a return, tax or fee under Part 10, 11 or 10.2 within state period."],
    [deadlineRule (active && q.requestedProperly) (q.ftbRequestsSupport && q.evidence == .none)
       "Proper FTB request supported by required evidence."],
    [issueDate (active && s.directorDeterminedPostponement) "State expiration or determined start" s.stateExpiresOrDeterminedStart],
    [deadlineRule active false "Any listed supporting document associated with this event suffices."],
    [proofOf .femaApproved "FEMA letter approving Stafford Act assistance."],
    [proofOf .sbaAward "SBA disaster loan program award letter."],
    [proofOf .professionalDeclaredRecordsDestroyed "Tax professional's declaration under penalty of perjury of destruction in the area of necessary records."],
    [proofOf .policeTheftLooting "Individual's law enforcement report of theft or looting during lawlessness in the affected area."],
    [proofOf .insuranceClaim "Related insurance claim by or on behalf of taxpayer."],
    [proofOf .documentedReliefFromQualifiedOrganization
       "Government, bank or §501(c)(3) housing, property, employment, public health, mortgage or business disaster relief verified."],
    [deadlineRule active false "FTB may adopt necessary or appropriate regulations."],
    [deadlineRule active false "FTB standards and guidance here outside the Administrative Procedure Act."],
    [deadlineRule active false "Amendments applicable to declarations on or after June 27, 2024."]]⟩

inductive EmergencyPlan where
 | federalDisaster (event : FederalEvent)
 | stateDisaster (event : DirectorRelief)
 deriving Repr, ToJson, FromJson

def emergencies : EmergencyPlan → Plan DeadlineEffect
 | .federalDisaster q => federalEmergency q
 | .stateDisaster s => stateEmergency s

def expiresFirst (provided : Bool) : DirectorRelief :=
   ⟨⟨2025,7,25⟩,true,false,true,some ⟨2025,10,31⟩,⟨2025,11,22⟩,true,true,true,
      if provided then .insuranceClaim else .none⟩

theorem aligned_end_on_request :
    let us := protectedPeriod (disasterExample 25)
    let ca := stateAdditional (expiresFirst true)
    ca=(us.map fun (_,stop) => (⟨2025,10,31⟩,stop)) ∧
    stateAdditional (expiresFirst false)=none ∧
    stateAdditional {expiresFirst false with ftbRequestedEvidence:=false}=ca ∧
    stateAdditional {expiresFirst true with properFTBRequest:=false}=none :=
   by decide +kernel

abbrev EmergencyPlanOutcome := Judgments DeadlineEffect
abbrev disasterTimeRule := readPlan emergencies

theorem disasterTime_cases (k : String) (x : EmergencyPlan) (v : EmergencyPlanOutcome) :
    resolve (disasterTimeRule k) x=some v ↔ permits (disasterTimeRule k) x v :=
  prescribed_effect (disasterTimeRule k) x v
end TaxLaw.CodeConstructionLaw
