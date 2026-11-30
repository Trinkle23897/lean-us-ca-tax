import TaxLaw.TitleReport
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open California.Statute (plusDays)
open Title (FiledBy Preliminary OrdinaryFiling Deadline LifeTransfer Development)
deriving instance Repr, ToJson, FromJson for Preliminary, OrdinaryFiling, LifeTransfer, Development
deriving instance Repr, ToJson for Deadline

structure ExemptLease where
  countyElection : Bool
  exemptRealty : Bool
  createdRenewedSubleasedOrAssigned : Bool
  transaction : Date
  stateOrLocalFeeOwner : Bool
  renewalOfPossession : Bool
  taxablePossessoryInterest : Bool
  lien : Date
  deriving Repr, ToJson, FromJson

inductive LocalNotice where
 | transfer (x : OrdinaryFiling) (atChange : Date) (inventoryOrRecording : Option Date)
 | preliminary (f : Preliminary)
 | uniform (caaAndInterestedPartiesConsulted transferIdentificationAndTermsComplete : Bool)
 | land (facts : ExemptLease)
 | separateAccount (f : LifeTransfer) (approvedAndConcluded10506 : Bool)
 | unrecorded (facts : Development)
 | information (covered inspect408 : Bool)
 | response (needed writtenRequest unmet480 : Bool)
 deriving Repr, ToJson, FromJson

inductive Statement where
 | outside
 | ordinary (deadline : Deadline) (date deemedFiled : Option Date)
    (canOmitNoticeDeclarationAndDuplication mayRecordDespiteMissingOrIncompleteStatement : Bool)
 | initial (exempt : Bool) (extraFeeMaximumDollars : Nat) (validSignature mayProceedDespiteFailure : Bool)
 | requiredUniformForm (consulted fieldsComplete : Bool)
 | ownerMustFileBy (last : Date)
 | publicOwner (holderExcusedOnRenewal : Bool) (usageDueUnlessOtherPermittedReports : Option Date)
    (penalizeHolderForAuthorityDefault : Bool)
 | extraStatement (deadline : Date) (additionalPenaltyDollars : Nat)
 | certifiedCopyNow
 | annualByFeb1 (initial : Date) (unitsSubjectToIndividualFailurePenalty : Nat)
 | keepConfidential (mayInspect : Bool)
 | mayUse441Without463Penalty
 | promptEstimate
 deriving Repr, ToJson, DecidableEq

def statementDay (x : Deadline) (change : Date) (inventoryOrRecording : Option Date) : Option Date :=
 match x with
 | .representativeByInventoryAndAppraisal | .atRecording => inventoryOrRecording
 | .trusteeIn150Days | .transfereeIn150Days => some (plusDays 150 change)
 | .assessorBy90Days => some (plusDays 90 change)
 | .none => none

def countyNotice : String → LocalNotice → Option (Resolution Statement)
 | "480", .transfer q day special => do
    guard (day.valid && special.all Date.valid &&
           q.properUSPostmarkOrCourierCertification.all Date.valid)
    let time := Title.whenOrdinary q
    let reply := Statement.ordinary time (statementDay time day special)
                      q.properUSPostmarkOrCourierCertification q.attachedToDeed true
    return .onlyWhen (time  !=  .none) .outside reply
 | "480.3", .preliminary q => do
    guard q.day.valid
    let (additional,exempt,signed,proceed) := Title.preliminary q
    return ⟨q.day.stamp≥19850701 || exempt,exempt,.outside,.initial false additional signed proceed,
            .initial true 0 signed true⟩
 | "480.4", .uniform consulted valid =>
    some (.onlyWhen true .outside (.requiredUniformForm consulted valid))
 | "480.5", .land x => do
    guard x.transaction.valid
    return .onlyWhen (x.exemptRealty && x.countyElection && x.createdRenewedSubleasedOrAssigned)
                .outside (.ownerMustFileBy (plusDays 60 x.transaction))
 | "480.6", .land x => do
    guard x.lien.valid
    let due := if x.taxablePossessoryInterest then some (ISO.afterMonths {x.lien with day:=15} 1) else none
    return .onlyWhen x.stateOrLocalFeeOwner .outside (.publicOwner x.renewalOfPossession due false)
 | "480.7", .separateAccount s _ => do
    guard s.day.valid
    return .onlyWhen (s.day.stamp≥19960101 && s.toOrFromDomestic10506OrForeignEquivalent)
                 .outside (.extraStatement (plusDays 45 s.day) (Title.insurerPenalty s))
 | "487", .separateAccount _ approved => some (.onlyWhen approved .outside .certifiedCopyNow)
 | "480.8", .unrecorded x => do
    let some d := x.writtenRequest | return .onlyWhen false .outside .outside
    guard d.valid
    let penalties := if !x.filed && x.individualRequestsSent then x.unitsFailingToRespond else 0
    return .onlyWhen x.residentialComplexEligibleDwellingsWithoutRecordedDeeds .outside
       (.annualByFeb1 (Title.followingFebruary d) penalties)
 | "481", .information covered allowed =>
    some ⟨covered,allowed,.outside,.keepConfidential false,.keepConfidential true⟩
 | "484", .response needed _ _ => some (.onlyWhen needed .outside .mayUse441Without463Penalty)
 | "485", .response _ requested failed => some (.onlyWhen (requested && failed) .outside .promptEstimate)
 | _,_ => none

def deathFiling (probate : Bool) : LocalNotice :=
 .transfer ⟨true,true,probate,true,false,false,.transferee,none,none⟩ ⟨2025,3,1⟩ (some ⟨2025,6,11⟩)

def agentPCOR : LocalNotice :=
  .preliminary ⟨⟨2025,7,1⟩,false,false,false,true,true,.agentOrEmployeeInWriting,true,true⟩
def publicGround : LocalNotice :=
  .land ⟨true,true,true,⟨2025,4,1⟩,true,true,true,⟨2025,1,1⟩⟩
def lifeAccount (days : Nat) : LocalNotice :=
  .separateAccount ⟨⟨2025,10,1⟩,true,.officer,true,some days⟩ true

theorem agent_and_fee :
  resolve (countyNotice "480.3") agentPCOR = some (.initial false 20 false true) := by decide +kernel

set_option maxRecDepth 20000 in
theorem death_deadlines :
  resolve (countyNotice "480") (deathFiling false) =
       some (.ordinary .trusteeIn150Days (some ⟨2025,7,29⟩) none false true) ∧
  resolve (countyNotice "480") (deathFiling true) =
       some (.ordinary .representativeByInventoryAndAppraisal (some ⟨2025,6,11⟩) none false true) :=
      by decide +kernel

theorem local_reporting (k : String) (x : LocalNotice) (v : Statement) :
    resolve (countyNotice k) x=some v ↔ permits (countyNotice k) x v :=
  prescribed_effect (countyNotice k) x v
end TaxLaw.RealEstateLaw
