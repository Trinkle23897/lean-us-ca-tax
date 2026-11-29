import TaxLaw.Options
import TaxLaw.SourceReading
namespace TaxLaw.EmployeeStock
open Lean SourceReading

-- Determine amounts at grant separately for each employer, parent or subsidiary.
-- Entity interests are the applicable proportional interests under §424(d)(2).
structure Ownership where
  directBP : Nat
  siblingsSpouseAncestorsLinealBP : Nat
  indirectEntitiesBP : Nat
  outstandingOptionsIncludingCurrentBP : Nat
  deriving Repr, ToJson, FromJson
def attributed (s : Ownership) :=
  s.directBP + s.siblingsSpouseAncestorsLinealBP + s.indirectEntitiesBP
def postGrant (s : Ownership) := attributed s+s.outstandingOptionsIncludingCurrentBP
def parentChain (directVotingBP : List Nat) :=
  !directVotingBP.isEmpty && directVotingBP.all (fun n => 5000 ≤ n && n ≤ 10000)

inductive TransferKind where
  | saleExchangeGiftOrTitle | inheritance | specifiedExchange | pledge
  | jointSurvivorshipCreated | jointEnded | spouse1041
  deriving Repr, ToJson, FromJson

def disposedCount (kind : TransferKind) (shares employeeRetains : Nat)
    (statutorySharesTenderedForISOBeforeHolding : Bool) :=
  match kind with
  | .saleExchangeGiftOrTitle => shares
  | .specifiedExchange => if statutorySharesTenderedForISOBeforeHolding then shares else 0
  | .jointEnded => shares - employeeRetains
  | .inheritance | .pledge | .jointSurvivorshipCreated | .spouse1041 => 0

def substituted (qualifyingTransaction additionalBenefits : Bool)
    (oldValue oldStrike newValue newStrike : Nat) :=
  qualifyingTransaction && !additionalBenefits &&
     (newValue:Int)-newStrike ≤ (oldValue:Int)-oldStrike
def newGrant (extendedOrRenewed addedBenefits properSubstitution solves423b9 acceleratesPartial : Bool) :=
  extendedOrRenewed || (addedBenefits && !properSubstitution && !solves423b9 && !acceleratesPartial)
def modifiedPrice (original : Nat) (fmvChanges : List Nat) :=
  fmvChanges.foldl max original

def stockTransfers : Article "US:424" :=
  ⟨direct (fun _ => true) (fun p : TransferKind × Nat × Nat × Bool =>
     (disposedCount p.1 p.2.1 p.2.2.1 p.2.2.2,
       match p.1 with | .spouse1041 => true | _ => false))⟩

def approvedTransfer (otherRequirements holding divestiture1043 : Bool) :=
  otherRequirements && (holding || divestiture1043)
def optionOrdinary (paid : Nat) : Nat × Nat × Nat := (0,0,paid)
def stockTransferTerms : Article "US:421" :=
  ⟨checked (fun p : Bool × Bool × Bool × Nat => p.1)
    (fun p => !approvedTransfer p.1 p.2.1 p.2.2.1)
    (fun p => Sum.inl (optionOrdinary p.2.2.2))
    (fun _ => Sum.inr "recognize affected income and employer deduction in disposition year without Chapter 24 withholding")
    (fun p => if !approvedTransfer p.1 p.2.1 p.2.2.1 then
        Sum.inr "recognize affected income and employer deduction in disposition year without Chapter 24 withholding"
      else Sum.inl (optionOrdinary p.2.2.2)) (fun _ _ => rfl)⟩
def incentiveConditions : Article "US:422" := ⟨direct (fun _ => true) ISO.calculate⟩

theorem excepted_transfers (count n : Nat) (special : Bool) :
    disposedCount .spouse1041 count 0 special = 0 ∧
    disposedCount .specifiedExchange count 0 true = count ∧
    disposedCount .jointEnded count n special = count-n := by simp [disposedCount]
theorem limited_divestiture (rest years : Bool) :
    approvedTransfer rest years true = rest ∧
    approvedTransfer false years true = false := by simp [approvedTransfer]
end TaxLaw.EmployeeStock
