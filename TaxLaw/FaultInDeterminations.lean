import TaxLaw.AssessmentDeadlines
import TaxLaw.PenaltyGrounds
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive FilingFailure where
  | none | failed | neglected | refused
  deriving Repr, DecidableEq, ToJson, FromJson
structure AssessedConduct where
  deficiencyDetermined : Bool
  basisExcludingPenaltiesCents : Nat
  failure : FilingFailure
  cause : DeficiencyCause
  role : RecipientPosition
  deriving Repr, ToJson, FromJson
def negligentPart (x : DeficiencyCause) := x.partlyNegligent || x.intentionalDisregard
def failureGround (src : String) (q : AssessedConduct) :=
  let refusal := q.failure == .neglected || q.failure == .refused
  let requiresRefusal := ["60303","7662","32291"].contains src
  let taxOnly := ["30224","60303","7662","8804","32291"].contains src
  (src != "7662" || q.role == .motorFuelSupplier) && (src != "8804" || q.role == .fuelUser) &&
    (if requiresRefusal then refusal else q.failure != .none) && fraudGround taxOnly q.cause
inductive FaultStage where
  | neglect | evasion | failedReturn
  deriving DecidableEq
def faultApplies (src : String) (kind : FaultStage) (q : AssessedConduct) : Bool :=
  match kind with
  | .neglect => q.deficiencyDetermined && negligentPart q.cause
  | .evasion => q.deficiencyDetermined && src != "43201.01" && fraudGround (src == "7673" || src == "60313") q.cause
  | .failedReturn => failureGround src q
def faultAmount (src : String) (kind : FaultStage) (q : AssessedConduct) : Nat :=
  let amount := q.basisExcludingPenaltiesCents
  if !faultApplies src kind q then 0
  else if kind == .neglect then Procedure.penaltyTen amount
  else (ExciseAssessment.estimated true true amount).2
def faultTerms (src : String) (kind : FaultStage) (q : AssessedConduct) :=
  let failed := kind == .failedReturn
  let ground := faultApplies src kind q
  let amount := faultAmount src kind q
  [clause ground False (Effect.instruction
    (if failed then "Add to the separate ten-percent penalty for failure to file."
     else "A fault affecting any part triggers the percentage on the entire determination.")),
   clause ground False (.rate (if kind == .neglect then 1000 else 2500) 1),
   clause ground False (.cents amount),
   clause (ground && failed) False (.cents (Procedure.penaltyTen q.basisExcludingPenaltiesCents + amount))]
def assessedFaultRows (src : String) (kind : FaultStage) (q : AssessedConduct) : Plan Effect :=
  ⟨src,[faultTerms src kind q]⟩

def faultExample : AssessedConduct :=
  ⟨true,10050,.neglected,{factualMistake with partlyNegligent := true, partlyFraudulent := true},.motorFuelSupplier⟩
theorem failure_and_neglect :
    faultAmount "40074" .neglect faultExample = 1005 ∧
    faultAmount "40075" .evasion faultExample = 2513 ∧
    faultAmount "7662" .failedReturn {faultExample with failure := .failed} = 0 ∧
    faultAmount "7662" .failedReturn faultExample = 2513 ∧
    faultAmount "8804" .failedReturn faultExample = 0 ∧
    faultAmount "30224" .failedReturn {faultExample with failure := .failed} = 2513 ∧
    faultAmount "40075" .evasion {faultExample with deficiencyDetermined := false} = 0 := by decide +kernel

inductive RegisteredPurchase where
  | vehicle | vessel | aircraft | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure RegistrationEvasion where
  bought : RegisteredPurchase
  registeredByPurchaserOutsideState : Bool
  purposeToEvadeCaliforniaSalesOrUseTax : Bool
  assessedTaxOnSalesPriceCents : Nat
  deriving Repr, ToJson, FromJson
def registrationPenalty (q : RegistrationEvasion) :=
  if q.bought != .other && q.registeredByPurchaserOutsideState && q.purposeToEvadeCaliforniaSalesOrUseTax then
    (q.assessedTaxOnSalesPriceCents+1)/2 else 0
def registrationPenaltyRows (src : String) (q : RegistrationEvasion) : Plan Effect :=
  let due := registrationPenalty q
  ⟨src,[[clause (due > 0) False (.rate 5000 1),clause (due > 0) False (.cents due)]]⟩
theorem registration_requires_intent (q : RegistrationEvasion) :
    registrationPenalty {q with purposeToEvadeCaliforniaSalesOrUseTax := false} = 0 := by
  simp [registrationPenalty]
end TaxLaw.StateProcedureLaw
