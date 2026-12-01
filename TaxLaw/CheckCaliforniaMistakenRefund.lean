import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive ReturnOfFunds where
  | paidRefund | allowedCredit | requestedOnly
  deriving Repr, DecidableEq, ToJson, FromJson

structure RefundError where
  account : Account
  transfer : ReturnOfFunds
  transferredCents : Nat
  correctlyPayableCents : Nat
  deriving Repr, ToJson, FromJson

inductive Contribution where
  | noneFound | filedClaimOnly | otherCause | noAgencyFindingYet
  deriving Repr, DecidableEq, ToJson, FromJson

structure InterestInvestigation where
  error : RefundError
  recoveryActionDate : Date
  findingsForPersonLiable : Contribution
  findingsForAllRelatedParties : Contribution
  repaymentDeterminationAddressedToPersonLiable : Bool
  /-- Time unit of service is a calendar day. -/
  notice : NoticeDocument
  deriving Repr, ToJson, FromJson

structure InterestRestriction where
  protectedPrincipalCents : Nat
  /-- None means service is still outstanding. -/
  noInterestBeforeDay : Option Int
  deriving Repr, DecidableEq, ToJson

def exonerated (a : Contribution) : Bool := a == .filedClaimOnly || a == .noneFound

def mistakenRun (p : Account) (x : InterestInvestigation) : Outcome InterestRestriction :=
  let e := x.error
  let a := x.findingsForPersonLiable
  let b := x.findingsForAllRelatedParties
  let service := if x.repaymentDeterminationAddressedToPersonLiable then methodTime p x.notice else none
  let start := if p == .sales then 19990701 else 20000101
  recordWhen (e.account == p && x.recoveryActionDate.stamp ≥ start && x.recoveryActionDate.year ≤ 2025 &&
      e.transfer == .paidRefund && e.transferredCents > e.correctlyPayableCents &&
      a != .otherCause && b != .otherCause)
    (x.recoveryActionDate.valid && exonerated a && exonerated b)
    "Recovery date and agency findings about the liable person and all related parties"
    ⟨e.transferredCents - e.correctlyPayableCents,service.map (· + 30)⟩

def mistakenLaw (p : Account) (x : InterestInvestigation) : Outcome InterestRestriction → Prop :=
  let e := x.error
  let parties := [x.findingsForPersonLiable,x.findingsForAllRelatedParties]
  let operative := (p = .sales ∧ x.recoveryActionDate.stamp ≥ 19990701) ∨
                   (p ≠ .sales ∧ x.recoveryActionDate.stamp ≥ 20000101)
  recordLaw (p = e.account ∧ operative ∧ x.recoveryActionDate.year ≤ 2025 ∧ e.correctlyPayableCents < e.transferredCents ∧
    e.transfer = .paidRefund ∧ Contribution.otherCause ∉ parties)
    (x.recoveryActionDate.valid ∧ ∀ f ∈ parties, f = .noneFound ∨ f = .filedClaimOnly)
    "Recovery date and agency findings about the liable person and all related parties" fun r =>
      r.protectedPrincipalCents + min e.transferredCents e.correctlyPayableCents = e.transferredCents ∧
      ∀ day, r.noInterestBeforeDay = some day ↔
        x.repaymentDeterminationAddressedToPersonLiable ∧ completedAt p x.notice (day - 30)

theorem mistaken_agrees (p : Account) (x : InterestInvestigation) (y : Outcome InterestRestriction) :
    mistakenRun p x = y ↔ mistakenLaw p x y := by
  apply record_agrees
  · simp; grind
  · simp [exonerated]; grind
  · rintro ⟨n,d⟩
    rw [InterestRestriction.mk.injEq,option_iff_some]
    simp only [← methodTime_agrees]
    cases x.repaymentDeterminationAddressedToPersonLiable <;>
      cases methodTime p x.notice <;> simp <;> grind

def claimOnlyRefund (p : Account) : InterestInvestigation :=
  ⟨⟨p,.paidRefund,5500,3700⟩,⟨2025,1,20⟩,.filedClaimOnly,.noneFound,true,⟨true,true,.portal 20 true false false⟩⟩

def erroneousInterest (p : Account) : Rule :=
  rule (mistakenLaw p) (mistakenRun p) (mistaken_agrees p) (claimOnlyRefund p)

theorem interest_after_service_only :
    let x := claimOnlyRefund .sales
    mistakenRun .sales x = .ordinary ⟨1800,some 50⟩ ∧
    mistakenRun .sales {x with notice := ⟨true,true,.portal 20 false false false⟩} = .ordinary ⟨1800,none⟩ ∧
    mistakenRun .sales {x with findingsForAllRelatedParties := .otherCause} = .outside := by
  decide +kernel

end TaxLaw.CheckCalifornia
