import TaxLaw.EarlierExemptions
namespace TaxLaw.RealLaw
open Lean
open California (Date)
inductive Authority where
  | required | discretionary | noDirectionHere
  deriving Repr,DecidableEq,ToJson
structure Request where
  specifiedByBoardInWriting : Bool
  controllerConcurs : Bool
  necessaryForAllowedClaimIdentification : Bool
  deriving Repr,ToJson,FromJson
def identification (vet : Bool) (x : Request) :=
  if !x.specifiedByBoardInWriting || !x.necessaryForAllowedClaimIdentification
  then Authority.noDirectionHere
  else if vet then .discretionary else if x.controllerConcurs then .required else .noDirectionHere
theorem provide_records (vet : Bool) (x : Request) (a : Authority) :
    some (identification vet x) = some a ↔
    (a = .required ↔ x.specifiedByBoardInWriting ∧ x.necessaryForAllowedClaimIdentification ∧ x.controllerConcurs ∧ vet = false) ∧
    (a = .discretionary ↔ x.specifiedByBoardInWriting ∧ x.necessaryForAllowedClaimIdentification ∧ vet) := by
  unfold identification
  cases a <;> grind
structure Census where
  residents : Nat
  spanishOrigin : Nat
  latestFederalDecennial : Bool
  deriving Repr,ToJson,FromJson
def bothLanguages (x : Census) : Option Authority :=
  if !x.latestFederalDecennial || x.residents == 0 || x.spanishOrigin > x.residents then none
  else some (if 10*x.spanishOrigin ≥ x.residents then .required else .discretionary)
theorem census_threshold (x : Census) (a : Authority) :
    bothLanguages x = some a ↔ x.latestFederalDecennial ∧ 0 < x.residents ∧
      x.spanishOrigin ≤ x.residents ∧
      ((a = .discretionary ∧ x.spanishOrigin*100 < x.residents*10) ∨
       (a = .required ∧ x.spanishOrigin*100 ≥ x.residents*10)) := by
  unfold bothLanguages;grind
structure AnnualClaim where
  grantedSince1974 : Bool
  titleChanged : Bool
  otherConditionsStillMet : Bool
  useHere : Realty.Occupation
  deriving Repr,ToJson,FromJson
def remain (x : AnnualClaim) :=
  ParcelClaims.carry (x.grantedSince1974,x.titleChanged,x.otherConditionsStillMet,x.useHere)
theorem renew_automatically (x : AnnualClaim) (b : Bool) :
    some (remain x) = some b ↔ (b = true ↔
     x.grantedSince1974 ∧ ¬x.titleChanged ∧ x.otherConditionsStillMet ∧ deemed x.useHere) := by
  have e := (stays_on_roll x.useHere _).mp rfl
  simp [remain,ParcelClaims.carry];grind

inductive Task where
  | verifyEligibilityPeriodicallyUnderBoardRules | sendChangeToAssessorAsSoonAsPossible
  | mailVeteransReminderBeforeLienIncludingPenaltiesAndDuty | mailHomeownerFormByJan15NoLateExcuse
  deriving Repr,DecidableEq,ToJson
structure Assessor where
  nowReceivingOwnerExemption : Bool
  recordedChange : Bool
  veteransExemptionLastYear : Bool
  titleChangedSincePriorLien : Bool
  eligibleDwelling : Bool
  bothAcquiredAndRecordedStrictlyBetweenLiens : Bool
  deriving Repr,ToJson,FromJson
def agency (t : Task) (x : Assessor) : Option Task :=
  let required := match t with
    | .verifyEligibilityPeriodicallyUnderBoardRules => x.nowReceivingOwnerExemption
    | .sendChangeToAssessorAsSoonAsPossible => x.recordedChange
    | .mailVeteransReminderBeforeLienIncludingPenaltiesAndDuty =>
      x.veteransExemptionLastYear && !x.titleChangedSincePriorLien
    | .mailHomeownerFormByJan15NoLateExcuse => x.eligibleDwelling && x.bothAcquiredAndRecordedStrictlyBetweenLiens
  if required then some t else none
def directedToAct (t : Task) (x : Assessor) : Prop :=
  match t with
  | .mailHomeownerFormByJan15NoLateExcuse => x.eligibleDwelling ∧ x.bothAcquiredAndRecordedStrictlyBetweenLiens
  | .mailVeteransReminderBeforeLienIncludingPenaltiesAndDuty => x.veteransExemptionLastYear ∧ ¬x.titleChangedSincePriorLien
  | .verifyEligibilityPeriodicallyUnderBoardRules => x.nowReceivingOwnerExemption = true
  | .sendChangeToAssessorAsSoonAsPossible => x.recordedChange = true
theorem required_step (t : Task) (x : Assessor) (a : Option Task) :
    some (agency t x) = some a ↔
    (directedToAct t x ∧ a = some t) ∨ (¬directedToAct t x ∧ a = none) := by
   cases t <;> simp [agency,directedToAct] <;> grind
def acquiring : Assessor := ⟨true,true,false,true,true,true⟩
end TaxLaw.RealLaw
