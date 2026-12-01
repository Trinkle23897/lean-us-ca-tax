import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalSecurityAccounts

namespace TaxLaw.CheckFederalSpecificLots
open Lean StatutoryCheck

open CheckFederalSecurityAccounts

-- Record the lots actually evidenced by delivery, written advice
-- or standing instructions. Times are on a single chronological
-- scale. A conflicting oral intention cannot override delivery.
inductive ProofOfSelection where
  | none
  | deliveredCertificates | directSingleCertificateWithWrittenRecord
  | broker (specifiedAt settlement rule15c6Deadline : Nat) (reasonableWrittenConfirmation : Bool)
  | standingInstruction
  | fiduciary (timelyBooks writtenDistributionOrAgentAdvice : Bool)
  | reserveBook (uniqueLotSpecifiedTimely confirmationDateDescriptionQuantity : Bool)
  | digitalBooks (enteredAt disposedAt : Nat)
      (unitsTraceable standingOrder safeHarbor202428Pending : Bool)
  | digitalBroker (enteredAt disposedAt : Nat) (identifiersAccepted : Bool)
  | digitalBrokerSingleMethod
  deriving Repr, ToJson, FromJson

def specific (crypto broker : Bool) : ProofOfSelection → Bool
  | .none => false
  | .deliveredCertificates | .directSingleCertificateWithWrittenRecord | .standingInstruction => !crypto
  | .broker atTime settlement deadline written => !crypto && written && atTime ≤ min settlement deadline
  | .fiduciary timely response | .reserveBook timely response => !crypto && timely && response
  | .digitalBooks atTime disposed traceable standing pending =>
    crypto && traceable && atTime ≤ disposed && (!broker || (!pending && (!standing || atTime < disposed)))
  | .digitalBroker atTime disposed acceptable => crypto && broker && acceptable && atTime ≤ disposed
  | .digitalBrokerSingleMethod => crypto && broker

def identified (c b : Bool) : ProofOfSelection → Prop
  | .none => False
  | .deliveredCertificates | .directSingleCertificateWithWrittenRecord | .standingInstruction => c = false
  | .broker atTime settlement deadline written =>
    written ∧ c = false ∧ atTime ≤ deadline ∧ atTime ≤ settlement
  | .fiduciary timely response | .reserveBook timely response => c = false ∧ response ∧ timely
  | .digitalBooks atTime disposed traceable standing pending =>
    c ∧ atTime ≤ disposed ∧ traceable ∧ (b → pending = false ∧ (standing → atTime < disposed))
  | .digitalBroker atTime disposed acceptable => b ∧ c ∧ atTime ≤ disposed ∧ acceptable
  | .digitalBrokerSingleMethod => b ∧ c

theorem deadline_by_asset (s b : Bool) (q : ProofOfSelection) :
    specific s b q = true ↔ identified s b q := by
  cases q <;> simp [specific,identified] <;> grind

structure Ticket where
  lot : Nat
  units : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

structure Selection where
  proof : ProofOfSelection
  identified : List Ticket
  -- §1.1012-1(j)(3)(iii): broker withholds these just-received
  -- units for backup withholding or exchange costs. This is the
  -- withheld transfer itself, separately from the original sale.
  withheldFromDigitalUnitsJustAcquired : Option Nat
  deriving Repr, ToJson, FromJson

def choose (crypto broker average : Bool) (q : Selection) (units : Nat) : Option (List Ticket) :=
  match q.withheldFromDigitalUnitsJustAcquired with
  | some id => if crypto && broker then some [⟨id,units⟩] else none
  | none => if !average && specific crypto broker q.proof then some q.identified else none

noncomputable def order (crypto broker average : Bool) (q : Selection) (units : Nat) :
    Option (List Ticket) := by
  classical
  exact if q.withheldFromDigitalUnitsJustAcquired.isSome then
      if crypto ∧ broker then q.withheldFromDigitalUnitsJustAcquired.map (fun id => [⟨id,units⟩])
      else none
    else if average ∨ ¬identified crypto broker q.proof then none else some q.identified

theorem instructions (c b a : Bool) (q : Selection) (n : Nat) :
    choose c b a q n = order c b a q n := by
  have h := deadline_by_asset c b q.proof
  cases t : q.withheldFromDigitalUnitsJustAcquired <;> simp [choose,order,t] <;> grind

def fifo : List Lot → Nat → List Ticket
  | [],_ => []
  | a::as,n =>
    if n = 0 then [] else
    ⟨a.id,min n a.units⟩ :: fifo as (n-a.units)

-- Reference allocation cuts each lot's half-open cumulative
-- interval at the count of units sold.
def cut : List Lot → Nat → Nat → List Ticket
  | [],_,_ => []
  | a::as,preceding,sold =>
    if sold ≤ preceding then [] else
    ⟨a.id,min sold (preceding+a.units)-preceding⟩ :: cut as (preceding+a.units) sold

theorem consumes_earliest (ls : List Lot) (sold before : Nat) :
    fifo ls (sold-before) = cut ls before sold := by
  induction ls generalizing before with
  | nil => rfl
  | cons l rest ih =>
    simp only [fifo,cut,show sold-before-l.units = sold-(before+l.units) by omega,ih]
    grind

theorem custody_cannot_override_withholding :
    choose true true false ⟨.digitalBooks 10 10 true false false,[⟨7,2⟩],some 6⟩ 2 = some [⟨6,2⟩] ∧
    specific true true (.digitalBooks 10 10 true false false) ∧
    specific true true (.digitalBooks 10 10 true false true) = false ∧
    specific true true (.digitalBooks 10 10 true true false) = false ∧
    specific false true (.broker 12 14 11 true) = false := by decide +kernel

end TaxLaw.CheckFederalSpecificLots
