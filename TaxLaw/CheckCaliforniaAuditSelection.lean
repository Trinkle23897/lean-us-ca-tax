import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive AuditActor where
  | taxpayer | feePayer | utility | serviceSupplier | seller | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AuditCharge where
  | taxedUnderPart | requiredToPayFeeCollectedUnderPart | utilitySubjectToPart
  | paidEmergencySurcharge | prc48000 | gov867040 | gov867048 | hsc2529941 | other
  deriving Repr, DecidableEq, ToJson, FromJson

def actors : Account → List AuditActor
  | .energy => [.utility]
  | .emergencyPhone => [.serviceSupplier,.seller]
  | .waste | .oil | .storage | .feeCollection => [.feePayer]
  | _ => [.taxpayer]

def charges : Account → List AuditCharge
  | .energy => [.utilitySubjectToPart]
  | .emergencyPhone => [.paidEmergencySurcharge]
  | .waste => [.prc48000]
  | .oil => [.gov867040,.gov867048]
  | .storage => [.hsc2529941]
  | .feeCollection => [.requiredToPayFeeCollectedUnderPart]
  | _ => [.taxedUnderPart]

structure AuditApplication where
  account : Account
  role : AuditActor
  charge : AuditCharge
  statutoryExemptions : Nat
  agencyRegardsExemptionsAsFew : Bool
  /-- Taxability issues and, for provisions expressly covering them,
      liability issues, each with a finding of clarity. -/
  clearlyDefined : List Bool
  agencyRegardsIssuesAsFew : Bool
  agreedToParticipate : Bool
  resourcesToFollowInstructions : Bool
  deriving Repr, ToJson, FromJson

def auditCriteria (p : Account) (x : AuditApplication) : Bool :=
  (charges p).contains x.charge && x.agreedToParticipate && x.resourcesToFollowInstructions &&
    (x.statutoryExemptions == 0 || x.agencyRegardsExemptionsAsFew) &&
    !x.clearlyDefined.isEmpty && (x.clearlyDefined.length == 1 || x.agencyRegardsIssuesAsFew) &&
    x.clearlyDefined.all id

def necessaryConditions (p : Account) (x : AuditApplication) : Prop :=
  (x.statutoryExemptions = 0 ∨ x.agencyRegardsExemptionsAsFew) ∧
  ((x.clearlyDefined.length = 1 ∨ (0 < x.clearlyDefined.length ∧ x.agencyRegardsIssuesAsFew)) ∧
     ∀ b ∈ x.clearlyDefined, b = true) ∧
  x.charge ∈ charges p ∧ x.agreedToParticipate ∧ x.resourcesToFollowInstructions

theorem criteria_agree (p : Account) (x : AuditApplication) :
    auditCriteria p x = true ↔ necessaryConditions p x := by
  cases h : x.clearlyDefined <;> simp [auditCriteria,necessaryConditions,List.all_eq_true,h]; grind

inductive EligibilityStandard where
  | efficientAuditingResourcesAndMaximumEffectiveness
  deriving Repr, DecidableEq, ToJson

inductive AuditDecision where
  | failsNecessaryConditions
  | agencyDecidesVoluntaryProgram (standard : EligibilityStandard)
  deriving Repr, DecidableEq, ToJson

/-- Each of the two sections has a distinct consequence. Clearing the
    statutory screens never obligates the authority to select the account. -/
def selectionRun (p : Account) (testCriteria : Bool) (x : AuditApplication) : Outcome AuditDecision :=
  resolveCases (p == x.account && (actors p).contains x.role)
    (testCriteria && !auditCriteria p x)
    (.agencyDecidesVoluntaryProgram .efficientAuditingResourcesAndMaximumEffectiveness)
    .failsNecessaryConditions

def selectionLaw (p : Account) (testCriteria : Bool) (x : AuditApplication) : Outcome AuditDecision → Prop :=
  legalCases (x.role ∈ actors p ∧ x.account = p) (¬(testCriteria → necessaryConditions p x))
    (.agencyDecidesVoluntaryProgram .efficientAuditingResourcesAndMaximumEffectiveness)
    .failsNecessaryConditions

theorem selection_agrees (p : Account) (t : Bool) (x : AuditApplication) (y : Outcome AuditDecision) :
    selectionRun p t x = y ↔ selectionLaw p t x y := by
  apply cases_agree
  · simp; grind
  · simp [← criteria_agree]

def auditRole (p : Account) := (actors p).headD .other

def auditApplication (p : Account) : AuditApplication :=
  ⟨p,auditRole p,(charges p).headD .other,0,false,[true],false,true,true⟩

def selection (p : Account) (criteria : Bool) : Rule :=
  rule (selectionLaw p criteria) (selectionRun p criteria) (selection_agrees p criteria) (auditApplication p)

theorem oil_fee_alternatives :
    auditCriteria .oil {auditApplication .oil with charge := .gov867048} = true ∧
    auditCriteria .oil {auditApplication .oil with charge := .prc48000} = false ∧
    selectionRun .oil true {auditApplication .oil with agreedToParticipate := false} =
      .special .failsNecessaryConditions ∧
    selectionRun .emergencyPhone true {auditApplication .emergencyPhone with role := .feePayer} =
      .outside := by decide +kernel

end TaxLaw.CheckCalifornia
