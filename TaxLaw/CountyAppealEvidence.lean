import TaxLaw.CountyDocuments
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Parcel (OfficeTime AssessmentAppeal EvidenceReport Minimal BOEForm)
deriving instance Repr, ToJson, FromJson for OfficeTime, BOEForm

inductive FilingProcedure where
  | extension (q : OfficeTime) (due : Date) (directorGrantedPersonally : Bool)
  | evidence (q : AssessmentAppeal)
  | minimum (x : Minimal)
  | signature (byCollector manualFiledWithSecretaryOfState sworn : Bool)
  | electronic (x : BOEForm)
  | acknowledgment (freeClerk signerAuthorized1181 : Bool)
  deriving Repr, ToJson, FromJson

inductive FilingPower where
  | unavailable
  | sameExtensionForDependentActs (last : Date) (notifyInWriting : List String)
               (reportToNextRegularBoardMeeting : Bool)
  | hearing (finding : EvidenceReport)
  | noAssessmentOrRollExemption (stateMaximum : Nat) (available : Bool)
  | facsimileWithEqualEffect
  | countyProceduresAndAcceptance (mustAcceptAndGiveEqualEffect : Bool) (optionalFee : Option Nat)
  | freeAcknowledgmentBySubstitute
  deriving Repr, ToJson, DecidableEq

def eSign (x : BOEForm) :=
  x.assessorElectronic441 && x.civil1633Signature &&
  x.perjuryBlockCoversAll && x.authenticationApproved

def countyProceeding : String → FilingProcedure → Option (Resolution FilingPower)
  | k,.extension q due personally => do
    guard (["155","155.3"].contains k && due.valid && q.days>0)
    let board := k=="155"
    let rightAgency := if board then q.assessmentOrBoardAct && q.grantedByBoardOrDirector
                        else q.auditorOrCollectorAct && q.grantedByController
    let parties := ["auditor","collector"] ++
                   (if board then ["grantee"] else ["assessor","board of supervisors"])
    return .onlyWhen (rightAgency && Parcel.permittedDays q) .unavailable
             (.sameExtensionForDependentActs (California.Statute.plusDays (min q.days 40) due)
                   parties (board && personally))
  | k,.evidence q => do
    guard (k=="166" || k=="167")
    let r ← (Parcel.argue q).toOption
    return .onlyWhen true .unavailable (.hearing r)
  | "155.20",.minimum x => do
    guard (x.lienDate.valid && x.lienDate.year≥2020 && x.countyAdoptedAndStillEffective.all Date.valid)
    return .onlyWhen true .unavailable (.noAssessmentOrRollExemption (Parcel.stateMaximum x) (Parcel.low x))
  | "168",.signature collector filed sworn =>
    some (.onlyWhen (collector && filed && sworn) .unavailable .facsimileWithEqualEffect)
  | "168.1",.electronic x =>
    some (.onlyWhen (eSign x) (.countyProceduresAndAcceptance false none)
           (.countyProceduresAndAcceptance true (some x.reasonableAcceptanceCost)))
  | "168.5",.acknowledgment free authorized =>
    some (.onlyWhen (free && authorized) .unavailable .freeAcknowledgmentBySubstitute)
  | _,_ => none

theorem new_work_cap (x : Minimal) (built : x.newConstructionIncluded) (ok : Parcel.low x) :
     x.adjustedBaseOrPersonalFull ≤ 10000 := Parcel.added_value x built ok

theorem assessor_exception (allRecords : Bool) :
    Parcel.presumes allRecords .escapeOmittedOwnership = false ∧
    Parcel.presumes allRecords .escapeOmittedBusiness = false ∧
    Parcel.presumes allRecords .escapeNoBuildingPermit = false := by
  have h := Parcel.omission_bars allRecords
  exact ⟨h.2.1,h.1,h.2.2⟩

theorem disaster_needed (q : OfficeTime) (month : q.days>30) :
    Parcel.permittedDays q ↔ q.publicCalamity ∧ q.days≤40 := by
  simp only [Parcel.permittedDays,decide_eq_true_eq]
  cases q.publicCalamity <;> simp_all

theorem signature_validity (f : BOEForm) :
   eSign f ↔ f.assessorElectronic441 ∧ f.civil1633Signature ∧
     f.perjuryBlockCoversAll ∧ f.authenticationApproved := by
  simp [eSign,and_assoc]

def countyChosen (y : Nat) (adopted temporary : Bool) : FilingProcedure :=
  .minimum ⟨⟨y,1,1⟩,if adopted then some ⟨2025,1,1⟩ else none,50000,false,true,
                               50000,true,temporary,false⟩

def boardDelay (controller disaster : Bool) : FilingProcedure :=
  .extension ⟨!controller,controller,controller,!controller,disaster,40⟩ ⟨2025,6,30⟩ (!controller)

theorem local_adoption_matters :
    resolve (countyProceeding "155.20") (countyChosen 2025 true false) =
       some (.noAssessmentOrRollExemption 50000 true) ∧
    resolve (countyProceeding "155.20") (countyChosen 2025 false false) =
       some (.noAssessmentOrRollExemption 50000 false) ∧
    resolve (countyProceeding "155.20") (countyChosen 2030 true false) =
       some (.noAssessmentOrRollExemption 10000 false) := by decide +kernel

theorem appeal_steps (k : String) (x : FilingProcedure) (v : FilingPower) :
    resolve (countyProceeding k) x=some v ↔ permits (countyProceeding k) x v :=
  prescribed_effect (countyProceeding k) x v
end TaxLaw.RealEstateLaw
