import TaxLaw.StatutoryCheck
import TaxLaw.BusinessDays

namespace TaxLaw.CheckFederalWashEvents
open Lean StatutoryCheck

open California (Date)

-- Enter sold and replacement quantities in the same units. The cost
-- and proceeds use one common integer scale per unit for all lots.
inductive Side where
  | securityOrOption
  | shortOrFuturesToSell (entered : Date) (ownedOrCommittedToAcquireAtOpening deliveredThoseShares : Bool)
  | redemptionOfMoneyMarketFund | other
  deriving Repr, ToJson, FromJson

structure Sale where
  id : Nat
  issue : Nat
  acquired : Date
  closed : Date
  sequenceOnDay : Option Nat
  side : Side
  dealer : Bool
  ordinaryCourse : Bool
  adjustedBasisPerUnit : Nat
  proceedsPerUnit : Nat
  units : Nat
  deriving Repr, ToJson, FromJson

def referenceDate (s : Sale) :=
  match s.side with
  | .shortOrFuturesToSell entered true true => entered
  | _ => s.closed

def Sale.valid (s : Sale) :=
  s.closed.valid2025 && s.acquired.valid && s.acquired.stamp ≤ s.closed.stamp &&
  match s.side with
  | .shortOrFuturesToSell d _ _ => d.valid && d.stamp ≤ s.closed.stamp
  | _ => true

inductive Action where
  | purchase | fullyTaxedExchange | purchaseContractOrOption | taxableCompensation
  | sale | openShort | sellFutures1234B | neither
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Holder where
  | taxpayer | taxpayerIRA | spouse | controlledCorporation | unrelated
  deriving Repr, DecidableEq, ToJson, FromJson

structure Replacement where
  id : Nat
  date : Date
  action : Action
  holder : Holder
  cashSettlementPossible : Bool
  issue : Nat
  otherSubstantiallyIdenticalIssues : List Nat
  availableUnits : Nat
  costOfAcquiredPropertyPerUnit : Option Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def acquisition : Action → Bool
  | .purchase | .fullyTaxedExchange | .purchaseContractOrOption | .taxableCompensation => true
  | _ => false

def paired (s : Side) (a : Action) : Bool :=
  match s with
  | .securityOrOption => acquisition a
  | .shortOrFuturesToSell _ owned delivered =>
    (owned && delivered && acquisition a) || a == .sale || a == .openShort || a == .sellFutures1234B
  | _ => false

def pairedEvents (s : Side) (a : Action) : Prop :=
  let buy := a ∈ [Action.purchase,.fullyTaxedExchange,.purchaseContractOrOption,.taxableCompensation]
  match s with
  | .shortOrFuturesToSell _ b c =>
    a ∈ [Action.sale,.openShort,.sellFutures1234B] ∨ (buy ∧ b = true ∧ c = true)
  | .securityOrOption => buy
  | .redemptionOfMoneyMarketFund | .other => False

theorem paired_exact (s : Side) (a : Action) : paired s a = true ↔ pairedEvents s a := by
  cases s <;> cases a <;> simp [paired,acquisition,pairedEvents]

def inWindow (x y : Date) := civilDay x ≤ civilDay y + 30 && civilDay y ≤ civilDay x + 30

def triggers (s : Sale) (r : Replacement) :=
  s.adjustedBasisPerUnit > s.proceedsPerUnit && !(s.dealer && s.ordinaryCourse) &&
  r.id != s.id && (r.holder == .taxpayer || (r.holder != .unrelated && acquisition r.action)) &&
  (r.issue == s.issue || r.otherSubstantiallyIdenticalIssues.contains s.issue) &&
  inWindow (referenceDate s) r.date && paired s.side r.action

def statutoryPair (s : Sale) (r : Replacement) : Prop :=
  let distance := (civilDay r.date : Int)-civilDay (referenceDate s)
  (-30 : Int) ≤ distance ∧ distance ≤ 30 ∧ pairedEvents s.side r.action ∧
    s.proceedsPerUnit < s.adjustedBasisPerUnit ∧ (s.dealer = false ∨ s.ordinaryCourse = false) ∧
    s.id ≠ r.id ∧ (s.issue = r.issue ∨ s.issue ∈ r.otherSubstantiallyIdenticalIssues) ∧
    (r.holder = .taxpayer ∨ (r.holder ∈ [Holder.taxpayerIRA,.spouse,.controlledCorporation] ∧
       r.action ∈ [Action.purchase,.fullyTaxedExchange,.purchaseContractOrOption,.taxableCompensation]))

theorem same_property_and_window (s : Sale) (r : Replacement) : triggers s r = true ↔ statutoryPair s r := by
  have take : acquisition r.action = true ↔
      r.action ∈ [Action.purchase,.fullyTaxedExchange,.purchaseContractOrOption,.taxableCompensation] := by
    cases r.action <;> simp [acquisition]
  have span : inWindow (referenceDate s) r.date = true ↔
      -30 ≤ (civilDay r.date : Int)-civilDay (referenceDate s) ∧
      (civilDay r.date : Int)-civilDay (referenceDate s) ≤ 30 := by
    simp [inWindow]
    omega
  simp [triggers,statutoryPair,span,take,paired_exact]
  cases r.holder <;> grind

theorem settlement_neutral (s : Sale) (r : Replacement) :
    triggers s {r with cashSettlementPossible := !r.cashSettlementPossible} = triggers s r := rfl

def loss (s : Sale) := s.adjustedBasisPerUnit - s.proceedsPerUnit

-- §1091(d) also applies to a loss disallowed under corresponding
-- prior law. Rev. Rul. 2008-5 denies a basis increase in an IRA.
def newBasis (s : Sale) (r : Replacement) :=
  if r.holder == .taxpayerIRA || !acquisition r.action then none
  else r.costOfAcquiredPropertyPerUnit.map (· + loss s)

def prescribedBasis (s : Sale) (r : Replacement) :=
  if r.holder ≠ .taxpayerIRA ∧ acquisition r.action = true then
    r.costOfAcquiredPropertyPerUnit.map (fun (p : Nat) => ((s.adjustedBasisPerUnit : Int) +
      ((p : Int)-s.proceedsPerUnit)).toNat)
  else none

theorem transfer_basis (s : Sale) (r : Replacement) (h : s.proceedsPerUnit ≤ s.adjustedBasisPerUnit) :
    newBasis s r = prescribedBasis s r := by
  have b (p : Nat) : ((s.adjustedBasisPerUnit : Int)+((p : Int)-s.proceedsPerUnit)).toNat = p + loss s := by
    unfold loss
    omega
  simp only [newBasis,prescribedBasis,b]
  clear b
  grind

end TaxLaw.CheckFederalWashEvents
