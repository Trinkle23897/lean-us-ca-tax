import TaxLaw.ReleaseClocks
import TaxLaw.PropertySecurity
import TaxLaw.Foreclosed
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure TraderRights
deriving instance Repr, FromJson, ToJson for DueProcess.Reconsider

inductive ReleaseQuestion where
  | mistakenLien (x : AgencyLien)
  | usefulStateRelease (facilitatesOrStateAndTaxpayer stateAndJointOwner
      obstructsLawfulTransaction wantsCreditorCopies : Bool)
  | permitSuspension (under6070or6072 : Bool) (mailedSpecifyingActionDate : Option Date) (action : Date)
  | federal (findingSatisfiedOrUnenforceable bondAcceptedForTaxAndInterest : Option Date)
  | remainderValue (remainingFMV securedDebt otherSeniorClaims : Nat)
  | otherOwner (petition : DueProcess.ThirdParty)
  | levy (q : DueProcess.Reconsider)
  deriving Repr, ToJson, FromJson

inductive DischargeRule where
  | noneHere
  | clearErroneousLien (outcome : ClearLien)
  | mayReleaseOrSubordinate
  | mustMailRelease (immediate additionalRequestedCopies : Bool)
  | preliminarySatisfied (yes : Bool)
  | mustIssueBy (day : Date)
  | mayDischargePart
  | otherOwner (mandatory : Bool) (review : Option DueProcess.Resolution)
  | levy (mustReleaseAndNotify expediteBusinessDecision wageLevyPromptRelease : Bool)
  deriving Repr, DecidableEq, ToJson

def discharge (k : String) : ProcedureRule ReleaseQuestion DischargeRule
  | .mistakenLien q => do
    guard (if q.income then k=="21019" else k=="7097")
    let ruling ← (removeMistake q).toOption
    return .onlyWhen true .noneHere (.clearErroneousLien ruling)
  | .usefulStateRelease both holder obstructs copies => do
    guard (k=="21019" || k=="7097")
    let fits := both || (holder && k=="7097")
    return ⟨fits,k=="21019",.noneHere,.mayReleaseOrSubordinate,.mustMailRelease obstructs (obstructs && copies)⟩
  | .permitSuspension covered sent act => do
    guard (k=="7098" && act.valid && !sent.any (fun d => !d.valid))
    let notice := sent.any (fun d => civilDay d+60≤civilDay act)
    return .onlyWhen covered .noneHere (.preliminarySatisfied notice)
  | .federal finding bond => do
    guard (k=="US:6325" && !(finding.toList++bond.toList).any (fun d => !d.valid))
    let first := (finding.map (fun d => earlier d bond)).orElse (fun _ => bond)
    let last := DueProcess.ordinaryRelease first
    return .onlyWhen first.isSome .noneHere ((last.map DischargeRule.mustIssueBy).getD .noneHere)
  | .remainderValue value tax senior => do
    guard (k=="US:6325")
    return .onlyWhen (value≥2*(tax+senior)) .noneHere .mayDischargePart
  | .otherOwner p => do
    guard (["US:6325","US:7426","19226"].contains k)
    let joint ← (DueProcess.remedies p).toOption
    return .onlyWhen true .noneHere
      (.otherOwner joint.dischargePropertyRequired (if k="19226" then joint.ca else joint.us))
  | .levy q => do
    guard (k=="US:6343")
    return .onlyWhen true .noneHere
      (.levy (DueProcess.mustRelease q) q.essentialBusinessEquipmentPreventsOperation q.wagesAgreedUncollectible)

def releaseInJuly (income obstructed : Bool) :=
  ReleaseQuestion.mistakenLien (julyRelease income obstructed)
def nominalRelease (income : Bool) :=
  match resolve (discharge (if income then "21019" else "7097")) (releaseInJuly income false) with
  | some (.clearErroneousLien q) => q.ordinaryReleaseLastDay
  | _ => none

theorem working_and_calendar_days :
  nominalRelease false=some ⟨2025,7,9⟩ ∧ nominalRelease true=some ⟨2025,7,14⟩ ∧
  resolve (discharge "7098") (.permitSuspension true (some ⟨2025,7,11⟩) ⟨2025,9,8⟩)=
    some (.preliminarySatisfied false) ∧
  resolve (discharge "7098") (.permitSuspension true (some ⟨2025,7,11⟩) ⟨2025,9,9⟩)=
    some (.preliminarySatisfied true) := by decide +kernel

def challengeCollateral (n : Nat) := ReleaseQuestion.otherOwner (DueProcess.attending .deposit false n)

def timelyValuationChallenge (k : String) (n : Nat) :=
  match resolve (discharge k) (challengeCollateral n) with
  | some (.otherOwner true (some review)) => some review.filedHereInTime
  | _ => none

theorem collateral_clocks :
  timelyValuationChallenge "19226" 60 = some true ∧ timelyValuationChallenge "19226" 61 = some false ∧
  timelyValuationChallenge "US:7426" 61 = some true ∧ timelyValuationChallenge "US:7426" 121 = some false :=
  by decide +kernel

theorem independent_hardship_rule (q : DueProcess.Reconsider) (h : q.determinedHardship) :
  resolve (discharge "US:6343") (.levy q)=
    some (.levy true q.essentialBusinessEquipmentPreventsOperation q.wagesAgreedUncollectible) := by
  rw [← DueProcess.agreement_does_not_block_hardship q h]
  rfl

theorem release_and_priority (k : String) (x : ReleaseQuestion) (v : DischargeRule) :
    resolve (discharge k) x=some v ↔ permits (discharge k) x v :=
  prescribed_effect (discharge k) x v
end TaxLaw.ReturnsAndCollectionLaw
