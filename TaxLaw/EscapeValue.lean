import TaxLaw.CommittedHousing
namespace TaxLaw.EscapeRoll
open SourceReading Procedure Merchants Lean
/-- Cases represent established legal findings. A mutually exclusive
    statutory ground is assigned externally. No inference of intent. -/
inductive Cause where
 | errorClaim (assessorError knewOmission homeOrDisabled failureToNotify timelyDifferentPurchaser : Bool)
 | endedUnder271or276
 | requiredCostOrBusinessStatementUnderreported (willfulOrFraudulent : Bool)
 | inventoryMisreported (knew : Bool)
 | evasion502 | fraud503 | failureToFile531
 deriving Repr,ToJson,FromJson
structure Adjustment where
  penaltyOnValuePercent : Nat
  addInterest : Bool
  deriving Repr,DecidableEq,ToJson
def charges (cause : Cause) (currentBeforeCompletion : Bool) : Adjustment :=
 let charge25 := if currentBeforeCompletion then 0 else 25
 match cause with
 | .errorClaim byAssessor knew special omitted transferred =>
    let forgiven := special && transferred
    ⟨if !forgiven && (knew || (special && omitted)) then charge25 else 0, !(forgiven || byAssessor)⟩
 | .endedUnder271or276 => ⟨0,false⟩
 | .requiredCostOrBusinessStatementUnderreported willful | .inventoryMisreported willful =>
    ⟨if willful then charge25 else 0,true⟩
 | .evasion502 => ⟨charge25,true⟩
 | .fraud503 => ⟨75,true⟩
 | .failureToFile531 => ⟨10,true⟩
theorem protected_buyer (err knew omission current : Bool) :
 charges (.errorClaim err knew true omission true) current = ⟨0,false⟩ := by simp [charges]
theorem accidental_omission (current : Bool) :
 charges (.requiredCostOrBusinessStatementUnderreported false) current = ⟨0,true⟩ := rfl
def liabilityAfterCharge (ratePPM valueWithPenaltyCents : Nat) :=
 California.ppm valueWithPenaltyCents ratePPM
structure Portion where
  interestBearingTaxCents : Nat
  months : Nat
  deriving Repr,ToJson,FromJson
def interestUnits (parts : List Portion) :=
 (parts.map (fun x => x.interestBearingTaxCents*x.months*3)).sum
structure Correction where
  cause : Cause
  beforeCurrentCompletion : Bool
  increaseInDollars : Nat
  rateOfEscapePPM : Nat
  interestBaseByDelinquency : List Portion
  singleAuthorityInterestComponentsAndNoOtherExceptionsVerified : Bool
  deriving Repr,ToJson,FromJson
structure Bill where
  legalCharge : Adjustment
  assessedPenaltyCents : Nat
  addedTaxCents : Nat
  interestTimes400Cents : Nat
  deriving Repr,DecidableEq,ToJson
def tax (c : Correction) : Except String Bill :=
 let q := charges c.cause c.beforeCurrentCompletion
 let p := c.increaseInDollars*q.penaltyOnValuePercent
 let t := liabilityAfterCharge c.rateOfEscapePPM (c.increaseInDollars*100+p)
 if !c.singleAuthorityInterestComponentsAndNoOtherExceptionsVerified ||
       (c.interestBaseByDelinquency.map Portion.interestBearingTaxCents).sum>t then
    .error "Confirm exclusive legal basis, period, penalty application, interest base and elapsed months."
 else .ok ⟨q,p,t,if q.addInterest then interestUnits c.interestBaseByDelinquency else 0⟩
def homeError (buyer : Bool) : Correction :=
 ⟨.errorClaim false true true false buyer,false,7000,10000,[⟨3500,12⟩,⟨3500,8⟩],true⟩
def proportionalPenalty (c : Cause) (q : Nat × Bool) :=
 q.1*(charges c q.2).penaltyOnValuePercent
def underestimate (q : Bool × Bool) := charges (.requiredCostOrBusinessStatementUnderreported q.1) q.2
def chargeOldBuyer (t : Nat) (claimantBuyer : Bool) :=
 20250101≤t && t≤20250701 && !claimantBuyer
theorem last_day (own : Bool) :
 chargeOldBuyer 20250701 own = !own ∧ chargeOldBuyer 20250702 own = false := by simp [chargeOldBuyer]
def estimated : Article "CA:501" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
   (fun (_writtenRequest,_unmet441or470) => "Estimate from information held and promptly assess.")⟩
def wrongfullyLow : Article "CA:502" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (coveredPersonal,willfulToEvade,causedUndervaluation) := q
    coveredPersonal && willfulToEvade && causedUndervaluation)⟩
def fraud : Article "CA:503" :=
  ⟨onFacts (proportionalPenalty .fraud503)⟩
def substantial : Article "CA:504" :=
  ⟨onFacts (proportionalPenalty .evasion502)⟩
def enter : Article "CA:505" :=
  ⟨CivicProperty.institution "If subject to penalty, enter assessment and penalty on the local roll as prescribed."⟩
def interest : Article "CA:506" :=
  ⟨onFacts interestUnits⟩
def missingClaim : Article "CA:531" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (omittedRequired441,causedLow,valueIfReported,entered) := q
    if omittedRequired441 && causedLow then valueIfReported-entered else 0)⟩
def lostEntitlement : Article "CA:531.1" :=
  ⟨onFacts tax⟩
def omittedCost : Article "CA:531.3" :=
  ⟨onFacts underestimate⟩
def businessProperty : Article "CA:531.4" :=
  ⟨onFacts underestimate⟩
def stock : Article "CA:531.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (knowing,current) := q
    charges (.inventoryMisreported knowing) current)⟩
def homePrice : Article "CA:531.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Bool =>
    let (assessorError,knew,failedTimelyNotice,bonaFideTransferStamp,buyerIsClaimant) := q
    charges (.errorClaim assessorError knew true failedTimelyNotice (chargeOldBuyer bonaFideTransferStamp buyerIsClaimant)) false)⟩
end TaxLaw.EscapeRoll
