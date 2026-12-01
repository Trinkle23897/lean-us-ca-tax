import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive DefendantAuthority where
  | taxAgency | treasurer | controller | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PaidItem where
  | tax | fee | interest | penalty | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure TransferOfClaim where
  /-- On the applicable account this is an assignment from the taxpayer,
      insurer, supplier, user or other payer named by that section. -/
  assigneeId : Nat
  acquiredUnderlyingBusiness : Bool
  succeededToInterestByAcquisition : Bool
  deriving Repr, ToJson, FromJson

structure RecoveryParties where
  account : Account
  defendant : DefendantAuthority
  recoveryOfPaidItem : Option PaidItem
  rtcCauseOfAction : Nat
  payerId : Nat
  broughtById : Nat
  inNameOfId : Nat
  assignments : List TransferOfClaim
  deriving Repr, ToJson, FromJson

inductive RecoveryAmount where
  | any | onlyTax | onlyFee | insurerTaxInterestPenalty
  deriving Repr, DecidableEq

def amountIn (scope : RecoveryAmount) (a : Option PaidItem) : Bool :=
  match scope with
  | .any => a.isSome
  | .onlyTax => a == some .tax
  | .onlyFee => a == some .fee
  | .insurerTaxInterestPenalty => a == some .tax || a == some .interest || a == some .penalty

def soughtBack (scope : RecoveryAmount) (a : Option PaidItem) : Prop :=
  match scope with
  | .any => a ≠ none
  | .onlyTax => a = some .tax
  | .onlyFee => a = some .fee
  | .insurerTaxInterestPenalty => a ∈ [some PaidItem.tax,some .interest,some .penalty]

theorem amount_agrees (scope : RecoveryAmount) (a : Option PaidItem) :
    amountIn scope a = true ↔ soughtBack scope a := by
  cases scope <;> cases a <;> simp [amountIn,soughtBack] <;> grind

/-- Statutes excepting a business successor from the definition of
    assignee also have a separate test of the identity of the payer. -/
structure JudgmentBars where
  assigneeBar : Bool
  separateOtherPayerBar : Bool
  deriving Repr, DecidableEq, ToJson

def standingRun (p : Account) (scope : RecoveryAmount) (successorException : Bool)
    (x : RecoveryParties) : Outcome JudgmentBars :=
  let defendant := if p == .motorFuel then x.defendant == .treasurer else
    p == .insurance || x.defendant == .taxAgency
  ordinaryWhen (x.account == p && defendant && amountIn scope x.recoveryOfPaidItem &&
    (p != .storage || x.rtcCauseOfAction == 50145))
    ⟨x.assignments.any (fun t => (t.assigneeId == x.broughtById || t.assigneeId == x.inNameOfId) &&
       !(successorException && t.acquiredUnderlyingBusiness && t.succeededToInterestByAcquisition)),
     p != .privateRail && p != .useFuel && x.payerId != x.broughtById⟩

def standingLaw (p : Account) (scope : RecoveryAmount) (successorException : Bool)
    (x : RecoveryParties) : Outcome JudgmentBars → Prop :=
  effectLaw (soughtBack scope x.recoveryOfPaidItem ∧ x.account = p ∧
    (p = .storage → x.rtcCauseOfAction = 50145) ∧
    (p = .motorFuel → x.defendant = .treasurer) ∧
    (p ≠ .insurance → p ≠ .motorFuel → x.defendant = .taxAgency)) fun b =>
      (b.assigneeBar ↔ ∃ t ∈ x.assignments,
        (t.assigneeId = x.inNameOfId ∨ t.assigneeId = x.broughtById) ∧
        ¬(successorException ∧ t.acquiredUnderlyingBusiness ∧ t.succeededToInterestByAcquisition)) ∧
      (b.separateOtherPayerBar ↔ x.broughtById ≠ x.payerId ∧ p ≠ .useFuel ∧ p ≠ .privateRail)

theorem standing_agrees (p : Account) (scope : RecoveryAmount) (exception : Bool)
    (x : RecoveryParties) (y : Outcome JudgmentBars) :
    standingRun p scope exception x = y ↔ standingLaw p scope exception x y := by
  apply effect_agrees
  · simp [amount_agrees]; grind
  · rintro ⟨a,b⟩
    rw [JudgmentBars.mk.injEq, bool_equivalence _ a, bool_equivalence _ b]
    simp [List.any_eq_true]; grind

def standing (p : Account) (scope : RecoveryAmount) (exception : Bool) : Rule :=
  rule (standingLaw p scope exception) (standingRun p scope exception) (standing_agrees p scope exception)
    ⟨p,if p == .motorFuel then .treasurer else .taxAgency,
      some (if scope == .onlyFee then .fee else .tax),if p == .storage then 50145 else 0,
      1,2,2,[⟨2,false,false⟩]⟩

theorem successor_exception_needs_both :
    standingRun .storage .onlyFee true
      ⟨.storage,.taxAgency,some .fee,50145,1,1,2,[⟨2,true,false⟩]⟩ = .ordinary ⟨true,false⟩ ∧
    standingRun .storage .onlyFee true
      ⟨.storage,.taxAgency,some .fee,50145,1,1,2,[⟨2,true,true⟩]⟩ = .ordinary ⟨false,false⟩ ∧
    standingRun .privateRail .any false
      ⟨.privateRail,.taxAgency,some .tax,0,1,2,2,[]⟩ = .ordinary ⟨false,false⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
