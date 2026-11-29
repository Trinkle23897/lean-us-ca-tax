import TaxLaw.SiteRebuild

namespace TaxLaw.Build
open Lean SourceReading California

inductive Equipment where
  | direct | spare (ownedAndDedicated : Bool) | shared | conveyanceOrOtherPower
  deriving Repr, ToJson, FromJson
inductive SystemType where
  | solar (isolatedActiveDevice poolOrSpa electrical : Bool) (part : Equipment)
  | rain (roofOrArtificialHardSurface captureRetainStoreForOnsite : Bool)
  deriving Repr, ToJson, FromJson
def solarType : SystemType → Bool
  | .solar .. => true
  | _ => false

def share : SystemType → Nat
  | .solar true false _ .direct => 100
  | .solar true false true (.spare true) => 100
  | .solar true false true .shared => 75
  | .rain true true => 100
  | _ => 0

structure FirstBuyer where
  originalBuildNoOccupationOrUseIntended : Bool
  boughtDirectBeforeReassessmentToBuilder : Bool
  builderAlreadyExcluded : Bool
  claimWithValuationAndRebates : Bool
  rebatesToEither : Nat
  deriving Repr, ToJson, FromJson

def extend (x : FirstBuyer) :=
  x.originalBuildNoOccupationOrUseIntended && x.boughtDirectBeforeReassessmentToBuilder &&
    !x.builderAlreadyExcluded && x.claimWithValuationAndRebates

structure Installation where
  kind : SystemType
  assessedFullValue : Nat
  subsequentOwnershipChange : Bool
  firstPurchase : Option FirstBuyer
  deriving Repr, ToJson, FromJson

/-- Dollar appraisals, cent output. System or one separately valued
    component with allocable rebates. Event on 2025–26 roll. -/
def excluded2025 (p : Installation) :=
  let value := share p.kind * p.assessedFullValue
  if p.subsequentOwnershipChange then 0 else
  match p.firstPurchase with
  | none => value
  | some x => if extend x then value - 100*x.rebatesToEither else 0

def continuedAfter2026 (previouslyQualified subsequentChange : Bool) :=
  previouslyQualified && !subsequentChange

def claimFromPurchase (purchase filed : Date) :=
  filed.stamp < 20270101 || ISO.within purchase 36 filed

def solar : Article "CA:73" := ⟨direct (fun p => solarType p.kind) excluded2025⟩
def rain : Article "CA:74.8" := ⟨direct (fun p => !solarType p.kind) excluded2025⟩

theorem mixed (amount : Nat) :
    excluded2025 ⟨.solar true false true .shared,amount,false,none⟩ = 75*amount := rfl

theorem no_duplicate (i : Installation) (b : FirstBuyer) (prior : b.builderAlreadyExcluded = true) :
    excluded2025 {i with firstPurchase := some b} = 0 := by simp [excluded2025,extend,prior]

inductive Safeguard where
  | waterSuppression | otherExtinction | detectAndSignal | exitOrSafeUntilRescue | other
  deriving BEq, Repr, ToJson, FromJson

structure Notice where
  noticeElapsedDays : Int
  supportingDocumentsWithinSixMonths : Bool
  portionIdentifiedByAuthorizedPerson : Bool
  deriving Repr, ToJson, FromJson

def timely (r : Notice) :=
  r.noticeElapsedDays ≤ 30 && r.supportingDocumentsWithinSixMonths && r.portionIdentifiedByAuthorizedPerson

structure Access where
  severePermanentResident : Bool
  eligible218 : Bool
  specialAdaptationOrMerelyIncidental : Bool
  requiredMedicalAndActualWorkStatements : Bool
  accessibilityForSubstantialPhysicalImpairment : Bool
  entirelyNewAddition : Bool
  notice : Notice
  deriving Repr, ToJson, FromJson

def homeRoute (p : Access) := p.severePermanentResident && p.eligible218

inductive Retrofit where
  | fire (type : Safeguard)
  | accessibility (p : Access)
  | seismic (fallingHazardOrStrengthening qualifiedLocalHazardTechnology
       unrelatedWork certifiedToBuildingDepartment : Bool) (p : Notice)
  deriving Repr, ToJson, FromJson

structure Project where
  complete : Date
  existingStructure : Bool
  improvement : Retrofit
  deriving Repr, ToJson, FromJson

def route : Retrofit → String
  | .fire _ => "74"
  | .seismic .. => "74.5"
  | .accessibility x => if homeRoute x then "74.3" else "74.6"

def protectedPart (p : Project) :=
  p.complete.valid && p.existingStructure &&
  match p.improvement with
  | .fire purpose => 19841107 ≤ p.complete.stamp && purpose != .other
  | .seismic fall approved unrelated certified n => (fall || approved) && !unrelated && certified && timely n
  | .accessibility x => if homeRoute x then
      19900606 ≤ p.complete.stamp && x.specialAdaptationOrMerelyIncidental && x.requiredMedicalAndActualWorkStatements
    else 19940607 ≤ p.complete.stamp && x.accessibilityForSubstantialPhysicalImpairment &&
      !x.entirelyNewAddition && timely x.notice

def retrofitRule (n : String) := direct (fun p => route p.improvement == n) protectedPart
def prevention : Article "CA:74" := ⟨retrofitRule "74"⟩
def disabledDwelling : Article "CA:74.3" := ⟨retrofitRule "74.3"⟩
def seismic : Article "CA:74.5" := ⟨retrofitRule "74.5"⟩
def access : Article "CA:74.6" := ⟨retrofitRule "74.6"⟩

theorem existing_only (x : Project) :
    protectedPart {x with existingStructure := false} = false := by simp [protectedPart]

structure Remediation where
  completed : Date
  qualifiedContaminatedPropertyRemediated : Bool
  originalOwner : Bool
  noParticipationAndNoUnrebuttedPresumption : Bool
  written : Notice
  physicalLossFromRemediation : Nat
  structureValueBefore : Nat
  wouldBeUncontaminated : Nat
  comparableStructureValue : Nat
  dissimilarStructureValue : Nat

def cleaned (s : Remediation) :=
  s.completed.valid && s.completed.stamp ≥ 19950101 && s.qualifiedContaminatedPropertyRemediated &&
    s.originalOwner && s.noParticipationAndNoUnrebuttedPresumption && s.written.noticeElapsedDays≤30 && s.written.supportingDocumentsWithinSixMonths &&
    2*s.physicalLossFromRemediation > s.structureValueBefore

def remediation : Article "CA:74.7" :=
  ⟨direct cleaned (fun s => 100*s.dissimilarStructureValue +
                          (100*s.comparableStructureValue-120*s.wouldBeUncontaminated))⟩
end TaxLaw.Build
