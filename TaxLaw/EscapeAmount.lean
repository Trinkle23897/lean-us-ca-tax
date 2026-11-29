import TaxLaw.SettledCost
namespace TaxLaw.RealLaw
open Lean
-- Covered additional assessment in dollars. The §504 percentage
-- applies to the additional assessed value, not the original bill.
structure Extra where
  extraAssessedDollars : Nat
  beforeCompletionOnCurrentRoll : Bool
  deriving Repr,ToJson,FromJson
def extraValue (q : Extra) :=
  q.extraAssessedDollars * (EscapeRoll.charges .evasion502 q.beforeCompletionOnCurrentRoll).penaltyOnValuePercent
theorem one_quarter (q : Extra) (n : Nat) :
    some (extraValue q) = some n ↔
    (q.beforeCompletionOnCurrentRoll ∧ n = 0) ∨
      (q.beforeCompletionOnCurrentRoll = false ∧ 4*n = 100*q.extraAssessedDollars) := by
  unfold extraValue EscapeRoll.charges
  cases q.beforeCompletionOnCurrentRoll <;> simp <;> omega
def timePrice (a : EscapeRoll.Portion) := a.months*a.interestBearingTaxCents
def interestFraction (a : List EscapeRoll.Portion) := (EscapeRoll.interestUnits a,400)
theorem three_quarters (a : List EscapeRoll.Portion) (r : Nat × Nat) :
    some (interestFraction a) = some r ↔ r.1 = (a.map timePrice).sum*3 ∧ r.2 = 400 := by
  have eq : EscapeRoll.interestUnits a = (a.map timePrice).sum*3 := by
    unfold EscapeRoll.interestUnits
    induction a <;> simp_all [timePrice,Nat.mul_comm,Nat.add_mul]
  cases r
  simp [interestFraction,eq,eq_comm]

structure Audit where
  ended271or276 : Bool
  notice284 : Bool
  indicationIncludingAudit : Bool
  improperOrEndedValue : Nat
  assessorMistake : Bool
  claimantKnew : Bool
  onUncompletedCurrentRoll : Bool
  deriving Repr,ToJson,FromJson
def checkedAfterAudit (x : Audit) :=
  let r := x.ended271or276 || x.notice284 || x.indicationIncludingAudit
  let v := x.improperOrEndedValue
  let ground := if x.ended271or276 then EscapeRoll.Cause.endedUnder271or276 else
     .errorClaim x.assessorMistake x.claimantKnew false false false
  let m := EscapeRoll.charges ground x.onUncompletedCurrentRoll
  if !r && v != 0 then none else some (Correction.mk r v (v*m.penaltyOnValuePercent) (m.addInterest && v > 0))
-- Single asserted ground. The special notification and bona-fide
-- purchaser provisions are considered separately when controlling.
def auditAction (x : Audit) (r : Correction) :=
    (r.investigate = true ↔ x.ended271or276 ∨ x.notice284 ∨ x.indicationIncludingAudit) ∧
    (¬ r.investigate → x.improperOrEndedValue = 0) ∧
    r.wronglyExemptValueDollars = x.improperOrEndedValue ∧
    (r.addInterest = true ↔ x.improperOrEndedValue > 0 ∧ ¬ x.ended271or276 ∧ ¬ x.assessorMistake) ∧
    r.penaltyValueCents = (if x.ended271or276 || !x.claimantKnew then 0 else
                             extraValue ⟨x.improperOrEndedValue,x.onUncompletedCurrentRoll⟩)
theorem terminated_value (x : Audit) (r : Correction) :
    checkedAfterAudit x = some r ↔ auditAction x r := by
  cases r
  unfold auditAction checkedAfterAudit extraValue
  cases x.ended271or276 <;> simp [EscapeRoll.charges] <;> grind
end TaxLaw.RealLaw
