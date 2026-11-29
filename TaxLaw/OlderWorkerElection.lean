import TaxLaw.PlanStockAppreciation
namespace TaxLaw.RetirementLaw
open Lean
/-- Screen the 2025 Forms 4972 and G-1 after classifying a lump sum.
    U.S. retirement bonds, corrective distributions and the actuarial
    value of an annuity are separated from the eligible cash amount.
    Prior elections are indexed by this recipient and participant. -/
inductive Inbound where
  | nonConduitIRA | conduitIRA | governmental457b | sheltered403b
  | qualifiedForSurvivingSpouse | otherQualified
  deriving Repr, DecidableEq, ToJson, FromJson

def disqualifiedTransfer (z : Nat × Inbound) :=
  2001 < z.1 && z.2 != .conduitIRA && z.2 != .otherQualified

structure SpecialPayment where
  event : Distribution
  yearsParticipatingBefore2025 : Nat
  exclusionsAndElectionHistoryReviewed : Bool
  distributionIn2025 : Bool
  amountsRolledOver : Nat
  participantOrSurvivorPreviouslyRolledOutOfGroupTaxFree : Bool
  planReceivedOnBehalf : List (Nat × Inbound)
  yearsPriorSpecialElectionForSameParticipant : List Nat
  retirementBondRedemptionCorrectiveOrFederalCivilAlternative : Bool
  deriving Repr, ToJson, FromJson

def eligibleRecipient (x : SpecialPayment) :=
  match x.event.recipient with
  | .beneficiary => x.event.cause.onDeath
  | .participant => !x.event.cause.onDeath && 5 ≤ x.yearsParticipatingBefore2025
  | .alternate q s _ => q && s && (x.event.cause.onDeath || 5 ≤ x.yearsParticipatingBefore2025)

def usableHistory (x : SpecialPayment) :=
  x.exclusionsAndElectionHistoryReviewed && x.distributionIn2025 && x.event.cause.payable.year ≤ 2025 &&
    x.planReceivedOnBehalf.all (fun z => z.1 ≤ 2025) &&
    x.yearsPriorSpecialElectionForSameParticipant.all (· < 2025)

def mayAverage (x : SpecialPayment) : Option Bool := do
  let paid ← lump x.event
  if !usableHistory x then none
  else some (paid && x.event.cause.birth.stamp < 19360102 && eligibleRecipient x &&
     !x.retirementBondRedemptionCorrectiveOrFederalCivilAlternative && x.amountsRolledOver == 0 &&
     !x.participantOrSurvivorPreviouslyRolledOutOfGroupTaxFree &&
     x.planReceivedOnBehalf.all (fun z => !disqualifiedTransfer z) &&
     x.yearsPriorSpecialElectionForSameParticipant.all (· ≤ 1986))

def Participation (x : SpecialPayment) :=
  let death := x.event.cause.onDeath
  (x.event.recipient = .beneficiary ∧ death) ∨
  (x.event.recipient = .participant ∧ ¬death ∧ 5 ≤ x.yearsParticipatingBefore2025) ∨
  (∃ n, x.event.recipient = .alternate true true n ∧ (death ∨ 5 ≤ x.yearsParticipatingBefore2025))

def PriorAllows (x : SpecialPayment) :=
  x.amountsRolledOver = 0 ∧ ¬x.participantOrSurvivorPreviouslyRolledOutOfGroupTaxFree ∧
    (∀ z ∈ x.planReceivedOnBehalf, z.1 ≤ 2001 ∨
      z.2 = .conduitIRA ∨ z.2 = .otherQualified) ∧
    ∀ y ∈ x.yearsPriorSpecialElectionForSameParticipant, y ≤ 1986

theorem death_or_participation (x : SpecialPayment) : eligibleRecipient x ↔ Participation x := by
  cases k:x.event.recipient <;> simp [eligibleRecipient,Participation,k] <;> grind

def SpecialEligible (x : SpecialPayment) (v : Bool) :=
  usableHistory x ∧ ∃ paid, LumpSum x.event paid ∧
    (v ↔ paid ∧ x.event.cause.birth.stamp ≤ 19360101 ∧ Participation x ∧
         ¬x.retirementBondRedemptionCorrectiveOrFederalCivilAlternative ∧ PriorAllows x)

theorem no_second_election (x : SpecialPayment) (v : Bool) :
    mayAverage x = some v ↔ SpecialEligible x v := by
  simp only [mayAverage,SpecialEligible,←payment_to_alternate,←death_or_participation,PriorAllows]
  cases lump x.event <;> simp only [Bind.bind,Option.bind_none,Option.bind_some] 
  · simp
  have q : x.planReceivedOnBehalf.all (fun z => !disqualifiedTransfer z) ↔
      ∀ z ∈ x.planReceivedOnBehalf, z.1 ≤ 2001 ∨ z.2 = .conduitIRA ∨ z.2 = .otherQualified := by
    simp [disqualifiedTransfer,or_assoc]
  cases v <;> simp [q] <;> grind

def inheritedPayment (day : Nat) : SpecialPayment :=
  ⟨inherited day,1,true,true,0,false,[],[],false⟩
end TaxLaw.RetirementLaw
