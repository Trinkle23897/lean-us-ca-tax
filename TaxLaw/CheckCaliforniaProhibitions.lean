import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive ProcessDefendant where
  | state | stateOfficer | stateOffice | county | city | district | localOfficer | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Restraint where
  | collectTax | assessTax | assessProperty | collectFee | collectSurcharge | collectOtherRequiredAmount
  | revokePermitIssuedUnderThisPart | revokeOtherPermitWithoutPaymentEnforcement | otherEnforcementOfRequiredPayment | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure JudicialProcess where
  account : Account
  defendant : ProcessDefendant
  /-- What conduct issuance of legal or equitable process would prevent. -/
  conduct : Restraint
  agencyDeterminedTax : Bool
  collectingPropertyTaxInBankruptcy : Bool
  deriving Repr, ToJson, FromJson

inductive ProtectedParties where
  | local | stateAndOfficer | stateAndOffice
  deriving Repr, DecidableEq

def protectedPerson (r : ProtectedParties) (d : ProcessDefendant) : Bool :=
  match r with
  | .local => d == .localOfficer || d == .county || d == .city || d == .district
  | .stateAndOfficer => d == .state || d == .stateOfficer
  | .stateAndOffice => d == .state || d == .stateOffice

def respondents (r : ProtectedParties) : List ProcessDefendant :=
  match r with
  | .local => [.county,.city,.district,.localOfficer]
  | .stateAndOfficer => [.state,.stateOfficer]
  | .stateAndOffice => [.state,.stateOffice]

theorem protected_agrees (r : ProtectedParties) (d : ProcessDefendant) :
    protectedPerson r d = true ↔ d ∈ respondents r := by cases r <;> simp [protectedPerson,respondents]; grind

inductive ProtectedActivity where
  | taxCollection | assessedMotorFuelTax | feeCollection | surchargeCollection
  | collectionOrEnforcement | assessmentOrCollection | railProperty
  deriving Repr, DecidableEq

def protectedActivity (r : ProtectedActivity) (x : JudicialProcess) : Bool :=
  let tax := x.conduct == .collectTax
  let anyCollection := tax || x.conduct == .collectFee || x.conduct == .collectSurcharge ||
    x.conduct == .collectOtherRequiredAmount
  match r with
  | .taxCollection => tax
  | .assessedMotorFuelTax => tax && x.agencyDeterminedTax
  | .feeCollection => x.conduct == .collectFee
  | .surchargeCollection => x.conduct == .collectSurcharge
  | .collectionOrEnforcement =>
      anyCollection || x.conduct == .revokePermitIssuedUnderThisPart || x.conduct == .otherEnforcementOfRequiredPayment
  | .assessmentOrCollection => tax || x.conduct == .assessTax
  | .railProperty => anyCollection || x.conduct == .assessProperty

def activityLaw (r : ProtectedActivity) (x : JudicialProcess) : Prop :=
  match r with
  | .taxCollection => x.conduct = .collectTax
  | .assessedMotorFuelTax => x.agencyDeterminedTax ∧ x.conduct = .collectTax
  | .feeCollection => x.conduct = .collectFee
  | .surchargeCollection => x.conduct = .collectSurcharge
  | .collectionOrEnforcement => x.conduct ∈ [Restraint.revokePermitIssuedUnderThisPart,.collectTax,.collectOtherRequiredAmount,
      .collectFee,.collectSurcharge,.otherEnforcementOfRequiredPayment]
  | .assessmentOrCollection => x.conduct ∈ [Restraint.assessTax,.collectTax]
  | .railProperty => x.conduct ∈ [Restraint.assessProperty,.collectTax,.collectOtherRequiredAmount,
      .collectFee,.collectSurcharge]

theorem activity_agrees (r : ProtectedActivity) (x : JudicialProcess) :
    protectedActivity r x = true ↔ activityLaw r x := by cases r <;> simp [protectedActivity,activityLaw] <;> grind

structure ProcessLimit where
  thisSectionForbidsIssuingRestraint : Bool
  countyMayRequestReasonableAttorneyFees : Bool
  deriving Repr, DecidableEq, ToJson

def processRun (p : Account) (r : ProtectedParties) (k : ProtectedActivity) (x : JudicialProcess) :=
  ordinaryWhen (p == x.account)
    (ProcessLimit.mk (protectedPerson r x.defendant && protectedActivity k x)
      (p == .stateProperty && x.collectingPropertyTaxInBankruptcy))

def processLaw (p : Account) (r : ProtectedParties) (k : ProtectedActivity) (x : JudicialProcess) :
    Outcome ProcessLimit → Prop :=
  effectLaw (x.account = p) fun a =>
    (a.thisSectionForbidsIssuingRestraint ↔ activityLaw k x ∧ x.defendant ∈ respondents r) ∧
    (a.countyMayRequestReasonableAttorneyFees ↔ x.collectingPropertyTaxInBankruptcy ∧ p = .stateProperty)

theorem process_agrees (p : Account) (r : ProtectedParties) (k : ProtectedActivity)
    (x : JudicialProcess) (y : Outcome ProcessLimit) :
    processRun p r k x = y ↔ processLaw p r k x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b⟩
    rw [ProcessLimit.mk.injEq, bool_equivalence _ a, bool_equivalence _ b]
    simp [protected_agrees,activity_agrees]; grind

def processLimit (p : Account) (r : ProtectedParties) (k : ProtectedActivity) : Rule :=
  let conduct := if k == .feeCollection then .collectFee else
    if k == .surchargeCollection then .collectSurcharge else Restraint.collectTax
  rule (processLaw p r k) (processRun p r k) (process_agrees p r k)
    ⟨p,if r == .local then .county else .state,conduct,true,p == .stateProperty⟩

theorem different_subjects :
    processRun .motorFuel .stateAndOfficer .assessedMotorFuelTax
      ⟨.motorFuel,.state,.collectTax,false,false⟩ = .ordinary ⟨false,false⟩ ∧
    processRun .stateProperty .local .taxCollection
      ⟨.stateProperty,.county,.assessProperty,true,true⟩ = .ordinary ⟨false,true⟩ ∧
    processRun .useFuel .stateAndOfficer .collectionOrEnforcement
      ⟨.useFuel,.stateOfficer,.revokePermitIssuedUnderThisPart,false,false⟩ = .ordinary ⟨true,false⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
